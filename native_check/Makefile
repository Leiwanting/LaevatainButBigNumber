# Makefile -- native numerical cross-check for Laevatain's Number.
#
# Bare C++17, zero external dependencies. This is a NUMERICAL cross-check,
# not a proof checker and not a third formalisation route (see README.md).
#
# Quick start:
#   make                       build ./checker (g++ by default)
#   make test                  build, run, assert "ALL CHECKS PASSED"
#   make CXX=clang++ clean all cross-compile with clang++
#   make BUILD=debug test      -O0 -g3 debug build
#   make WERROR=1 all          warnings are errors
#   make help                  list every target
#
# Design notes:
#   * Two-stage compile/link with -MMD -MP auto-dependencies, so adding a
#     second .cpp to SRCS needs no rule changes. Only depfiles that already
#     exist are included (-include $(wildcard ...)), and every .d has an
#     explicit empty rule: no implicit-rule search, no "remake included
#     makefile" re-exec on a first (or -j) build, and no spurious error when
#     some but not all depfiles exist in a multi-source build.
#   * compiler.stamp records the exact compiler/flags signature. Changing
#     CXX / CXXFLAGS / BUILD / LDFLAGS forces a rebuild even without `clean`,
#     which is what "make CXX=clang++ all" should do; an unchanged signature
#     touches nothing (incremental builds stay quiet). The signature is
#     written with make's $(file ...) and compared with cmp, so it is never
#     interpolated into a shell string (no quote/$/backslash breakage); the
#     recipe line carrying it also has a real ':' command so that after
#     expansion it is never an empty '@'-only line.
#   * BUILD / WERROR are opt-in overlays; default flags match README.md and
#     .github/workflows/ci.yml exactly (-std=c++17 -O2 -Wall -Wextra -pedantic).
#   * The binary stays at ./checker because CI runs `./checker` directly.
#
# ---- Supported toolchain versions ----------------------------------------
# GNU Make >= 4.0 is REQUIRED (hard floor). The binding feature is the
# $(file ...) function in the compiler.stamp rule, added in GNU Make 4.0
# (2013-10-09). Everything else here is older: .DEFAULT_GOAL is 3.81,
# .DELETE_ON_ERROR / .SUFFIXES / .PHONY / $(subst) / $(call) / $(filter-out) /
# $(wildcard) / -include / static pattern rules predate 4.0.
#   Tested: GNU Make 4.3 (system) and 4.4.1 (user-bundled).
#   NOT supported: 3.81 / 3.82 / 3.99 and any BSD make without $(file).
# C++ compiler: any toolchain with working C++17 and -MMD -MP; -MMD -MP is
#   a compiler feature (GCC/Clang), NOT a GNU Make version requirement.
# Tested compilers: g++ 11.4.0-1ubuntu1~22.04.3, Ubuntu clang 14.0.0-1ubuntu1.1.
# For the optional CMake path, see CMakeLists.txt (its own version floor is
# higher than the 3.10 declared by cmake_minimum_required).

# ---- User-overridable configuration -------------------------------------
CXX       ?= g++
CPPFLAGS  ?=
CXXFLAGS  ?= -std=c++17 -O2 -Wall -Wextra -pedantic
LDFLAGS   ?=
LDLIBS    ?=
# BUILD: release | debug.  WERROR=1 promotes warnings to errors.
BUILD     ?= release
WERROR    ?=
CMAKE     ?= cmake
CTEST     ?= ctest
CXX_GNU   ?= g++
CXX_CLANG ?= clang++

ifeq ($(BUILD),debug)
  CXXFLAGS += -O0 -g3
else ifneq ($(filter-out release,$(BUILD)),)
  $(error BUILD must be 'release' or 'debug', got '$(BUILD)')
endif
ifneq ($(strip $(WERROR)),)
  CXXFLAGS += -Werror
endif
CXXFLAGS += -MMD -MP

# ---- Layout --------------------------------------------------------------
TARGET   := checker
SRCS     := checker.cpp
OBJS     := $(SRCS:.cpp=.o)
DEPS     := $(OBJS:.o=.d)
STAMP     := compiler.stamp
# Self-contained: derived from STAMP above, never from an external variable.
STAMP_TMP := $(STAMP).tmp
LOG       := checker.log
CROSSDIR  := cross-build
CMAKEDIR  := build

# Cross-check builds must not emit .d files into the source tree.
CROSSFLAGS := $(filter-out -MMD -MP,$(CXXFLAGS))
COMPILER_SIG := $(CXX) $(CPPFLAGS) $(CXXFLAGS) $(LDFLAGS) $(LDLIBS) $(BUILD)

# POSIX-shell single-quote escaping for the few *display-only* interpolations:
# an embedded ' becomes '\'' so a user-supplied flag cannot close the quote.
# (The signature itself never goes through the shell; see the stamp rule.)
shq = $(subst ','\'',$(1))

.DEFAULT_GOAL := all
.DELETE_ON_ERROR:
.SUFFIXES:
.PHONY: all build test check run info help clean distclean cross \
        negative-control cmake-test FORCE

# ---- Build ---------------------------------------------------------------
all: ## Build ./checker (default target)
all: $(TARGET)

build: ## Alias for all
build: all

$(TARGET): $(OBJS) $(STAMP)
	@printf '  LINK     %s\n' $@
	@$(CXX) $(LDFLAGS) -o $@ $(OBJS) $(LDLIBS)

$(OBJS): %.o: %.cpp $(STAMP)
	@printf '  CXX      %s\n' $<
	@$(CXX) $(CPPFLAGS) $(CXXFLAGS) -c -o $@ $<

# FORCE makes the signature check run every invocation; the stamp is only
# replaced (by mv) when it actually differs, so unchanged builds stay quiet.
# $(file ...) is expanded by make while this recipe is expanded, before any
# shell line runs: the signature reaches the filesystem without ever being
# parsed by a shell. The leading ':' is a real POSIX no-op command, so the
# line is never an empty '@'-only line whose handling could vary by version.
# cmp decides without printf/echo/quotes entirely. GNU Make >= 4.0 (4.3/4.4.1).
$(STAMP): FORCE
	@: $(file >$(STAMP_TMP),$(COMPILER_SIG))
	@if cmp -s $(STAMP_TMP) $(STAMP); then rm -f $(STAMP_TMP); \
	 else printf '  CONFIG   %s (BUILD=%s)\n' \
	        '$(call shq,$(firstword $(COMPILER_SIG)))' '$(call shq,$(BUILD))'; \
	      mv -f $(STAMP_TMP) $(STAMP); fi

FORCE:

# First-build race fix (GNU Make manual 4.13 "Auto-Dependency Generation"):
# the empty rule stops implicit-rule search / remake-re-exec for missing .d.
# Including only $(wildcard $(DEPS)) means the first build includes nothing
# at all, and a future multi-SRCS build with *some* depfiles missing stays
# quiet (-include, not include, so no version-dependent "no such file" abort).
$(DEPS): ;
-include $(wildcard $(DEPS))

# ---- Run / verify --------------------------------------------------------
test: ## Build, run, and assert "ALL CHECKS PASSED" (log: checker.log)
test: $(TARGET)
	@printf '  RUN      ./%s\n' $(TARGET)
	@./$(TARGET) > $(LOG) 2>&1 || \
	  { cat $(LOG); printf '  FAILED   numerical cross-check (nonzero exit)\n'; exit 1; }
	@cat $(LOG)
	@grep -q 'ALL CHECKS PASSED' $(LOG) || \
	  { printf '  FAILED   missing ALL CHECKS PASSED marker\n'; exit 1; }
	@printf '  OK       all checks passed; log: %s\n' $(LOG)

check: ## Alias for test
check: test

run: ## Just run ./checker (no marker assertion)
run: $(TARGET)
	@./$(TARGET)

# ---- Optional cross-toolchain paths --------------------------------------
cross: ## Byte-for-byte compare g++ vs clang++ outputs (CXX_CLANG override)
	@command -v $(CXX_CLANG) >/dev/null 2>&1 || \
	  { printf '  FAILED   %s not found; set CXX_CLANG=<path>\n' '$(call shq,$(CXX_CLANG))'; exit 1; }
	@mkdir -p $(CROSSDIR)
	@printf '  CXX      %s -> %s/checker-gnu\n' '$(call shq,$(CXX_GNU))' '$(call shq,$(CROSSDIR))'
	@$(CXX_GNU) $(CPPFLAGS) $(CROSSFLAGS) $(LDFLAGS) -o $(CROSSDIR)/checker-gnu $(SRCS) $(LDLIBS)
	@printf '  CXX      %s -> %s/checker-clang\n' '$(call shq,$(CXX_CLANG))' '$(call shq,$(CROSSDIR))'
	@$(CXX_CLANG) $(CPPFLAGS) $(CROSSFLAGS) $(LDFLAGS) -o $(CROSSDIR)/checker-clang $(SRCS) $(LDLIBS)
	@$(CROSSDIR)/checker-gnu > $(CROSSDIR)/gnu.log
	@$(CROSSDIR)/checker-clang > $(CROSSDIR)/clang.log
	@diff -u $(CROSSDIR)/gnu.log $(CROSSDIR)/clang.log
	@printf '  OK       outputs identical (%s lines)\n' "$$(wc -l < $(CROSSDIR)/gnu.log)"

negative-control: ## Corrupt fOnly3 and require failure (mirrors CI)
	@mkdir -p $(CROSSDIR)
	@sed 's/return n == 3 ? 3 : n + 1;/return n + 1;/' $(SRCS) > $(CROSSDIR)/bad.cpp
	@$(CXX_GNU) $(CPPFLAGS) $(CROSSFLAGS) $(LDFLAGS) -o $(CROSSDIR)/bad_checker $(CROSSDIR)/bad.cpp
	@if $(CROSSDIR)/bad_checker > $(CROSSDIR)/bad.log 2>&1; then \
	   printf '  FAILED   corrupted model was accepted\n'; exit 1; fi
	@grep -q 'FAIL' $(CROSSDIR)/bad.log
	@printf '  OK       corrupted model rejected\n'

cmake-test: ## Optional CMake 4.x path: configure, build, ctest
	@$(CMAKE) -S . -B $(CMAKEDIR) -DCMAKE_CXX_COMPILER=$(CXX)
	@$(CMAKE) --build $(CMAKEDIR)
	@$(CTEST) --test-dir $(CMAKEDIR) --output-on-failure

# ---- Introspection -------------------------------------------------------
info: ## Print effective compiler, flags, sources and layout
	@printf '  CXX        %s\n' '$(call shq,$(CXX))'
	@-$(CXX) --version 2>/dev/null | head -1
	@printf '  BUILD      %s\n' '$(call shq,$(BUILD))'
	@printf '  CPPFLAGS   %s\n' '$(call shq,$(strip $(CPPFLAGS)))'
	@printf '  CXXFLAGS   %s\n' '$(call shq,$(strip $(CXXFLAGS)))'
	@printf '  LDFLAGS    %s\n' '$(call shq,$(strip $(LDFLAGS)))'
	@printf '  LDLIBS     %s\n' '$(call shq,$(strip $(LDLIBS)))'
	@printf '  SRCS       %s\n' '$(call shq,$(SRCS))'
	@printf '  TARGET     %s\n' '$(call shq,$(TARGET))'
	@printf '  MAKE       %s\n' "$$(make --version 2>/dev/null | head -1)"

help: ## List all targets
	@trap '' PIPE; \
	  printf 'native_check targets (CXX=%s, BUILD=%s):\n\n' '$(call shq,$(CXX))' '$(call shq,$(BUILD))'; \
	  grep -hE '^[a-zA-Z0-9_.-]+:.*## ' $(firstword $(MAKEFILE_LIST)) | \
	    awk 'BEGIN { FS = ":.*## " } { printf "  %-18s %s\n", $$1, $$2 }' | sort -u 2>/dev/null; \
	  printf '\nOverrides: CXX, CXXFLAGS, CPPFLAGS, LDFLAGS, LDLIBS, BUILD, WERROR,\n' 2>/dev/null; \
	  printf '           CMAKE, CTEST, CXX_GNU, CXX_CLANG\n' 2>/dev/null; \
	  exit 0

# ---- Housekeeping --------------------------------------------------------
clean: ## Remove binaries, objects, depfiles, stamp, logs, cross-build dir
	@printf '  CLEAN\n'
	@rm -f $(TARGET) $(OBJS) $(DEPS) $(STAMP) $(STAMP_TMP) $(LOG)
	@rm -rf $(CROSSDIR)

distclean: ## clean + remove the CMake build/ tree
distclean: clean
	@rm -rf $(CMAKEDIR)

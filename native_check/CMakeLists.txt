# CMakeLists.txt -- optional CMake path for the native numerical checker.
# Provided because the user bundled CMake 4.4.5 + GNU Make 4.4.1.
# The authoritative build is still the plain Makefile; this is a second,
# independently checked build route, not a new formalization route.
#
# ---- Supported toolchain versions ----------------------------------------
# CMake >= 3.20 for the DOCUMENTED command chain (README / Makefile's
# cmake-test target / CI native job):
#   * `cmake -S . -B build`   : -S / -B became documented in CMake 3.13
#                               (before that -B was undocumented).
#   * `ctest --test-dir build`: --test-dir was added in CMake 3.20.
#   * `cmake --build build`   : much older; not the binding constraint.
# So 3.10 / 3.12 / 3.19 can parse this file but CANNOT run the full chain.
# Tested: CMake 4.4.5 (user-bundled); CMake 3.20+ expected to work.
#
# The declaration below is intentionally left unchanged: 3.10 is the floor
# for the CMakeLists.txt SYNTAX itself, not for the command-line flow.
#   * `project(... LANGUAGES CXX)`  : CMake 3.0
#   * CMAKE_CXX_STANDARD / _REQUIRED / _EXTENSIONS : CMake 3.1
#   * `add_test(NAME ...)`, target_compile_options, PASS_REGULAR_EXPRESSION
#     : all available by 3.10.
#   * The `min...max` range syntax is CMake 3.12+; on 3.10/3.11 the `...4.4`
#     part is ignored and policies are set from 3.10 (documented behavior).
# GNU Make >= 4.0 is required when using the Unix Makefiles generator here
# (see Makefile header: $(file ...) in the compiler.stamp rule).
cmake_minimum_required(VERSION 3.10...4.4)
project(laevatain_native_check LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

add_executable(checker checker.cpp)

if(CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
  target_compile_options(checker PRIVATE -O2 -Wall -Wextra -pedantic)
endif()

enable_testing()
add_test(NAME numerical_cross_check COMMAND checker)
set_tests_properties(numerical_cross_check PROPERTIES
  PASS_REGULAR_EXPRESSION "ALL CHECKS PASSED")

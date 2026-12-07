import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block37632
theorem hp450311 : Nat.Prime 450311 := by norm_num
theorem hc1450311 : (K28Cubic.c1 : ZMod 450311) ≠ 0 := by decide
theorem hpExp450311 : ¬ 450311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450343 : Nat.Prime 450343 := by norm_num
theorem hc1450343 : (K28Cubic.c1 : ZMod 450343) ≠ 0 := by decide
theorem hpExp450343 : ¬ 450343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450361 : Nat.Prime 450361 := by norm_num
theorem hc1450361 : (K28Cubic.c1 : ZMod 450361) ≠ 0 := by decide
theorem hpExp450361 : ¬ 450361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450367 : Nat.Prime 450367 := by norm_num
theorem hc1450367 : (K28Cubic.c1 : ZMod 450367) ≠ 0 := by decide
theorem hpExp450367 : ¬ 450367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450377 : Nat.Prime 450377 := by norm_num
theorem hc1450377 : (K28Cubic.c1 : ZMod 450377) ≠ 0 := by decide
theorem hpExp450377 : ¬ 450377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450383 : Nat.Prime 450383 := by norm_num
theorem hc1450383 : (K28Cubic.c1 : ZMod 450383) ≠ 0 := by decide
theorem hpExp450383 : ¬ 450383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450391 : Nat.Prime 450391 := by norm_num
theorem hc1450391 : (K28Cubic.c1 : ZMod 450391) ≠ 0 := by decide
theorem hpExp450391 : ¬ 450391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450403 : Nat.Prime 450403 := by norm_num
theorem hc1450403 : (K28Cubic.c1 : ZMod 450403) ≠ 0 := by decide
theorem hpExp450403 : ¬ 450403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450413 : Nat.Prime 450413 := by norm_num
theorem hc1450413 : (K28Cubic.c1 : ZMod 450413) ≠ 0 := by decide
theorem hpExp450413 : ¬ 450413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450421 : Nat.Prime 450421 := by norm_num
theorem hc1450421 : (K28Cubic.c1 : ZMod 450421) ≠ 0 := by decide
theorem hpExp450421 : ¬ 450421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450431 : Nat.Prime 450431 := by norm_num
theorem hc1450431 : (K28Cubic.c1 : ZMod 450431) ≠ 0 := by decide
theorem hpExp450431 : ¬ 450431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450479 : Nat.Prime 450479 := by norm_num
theorem hc1450479 : (K28Cubic.c1 : ZMod 450479) ≠ 0 := by decide
theorem hpExp450479 : ¬ 450479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450481 : Nat.Prime 450481 := by norm_num
theorem hc1450481 : (K28Cubic.c1 : ZMod 450481) ≠ 0 := by decide
theorem hpExp450481 : ¬ 450481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450493 : Nat.Prime 450493 := by norm_num
theorem hc1450493 : (K28Cubic.c1 : ZMod 450493) ≠ 0 := by decide
theorem hpExp450493 : ¬ 450493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450533 : Nat.Prime 450533 := by norm_num
theorem hc1450533 : (K28Cubic.c1 : ZMod 450533) ≠ 0 := by decide
theorem hpExp450533 : ¬ 450533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450563 : Nat.Prime 450563 := by norm_num
theorem hc1450563 : (K28Cubic.c1 : ZMod 450563) ≠ 0 := by decide
theorem hpExp450563 : ¬ 450563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450581 : Nat.Prime 450581 := by norm_num
theorem hc1450581 : (K28Cubic.c1 : ZMod 450581) ≠ 0 := by decide
theorem hpExp450581 : ¬ 450581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450601 : Nat.Prime 450601 := by norm_num
theorem hc1450601 : (K28Cubic.c1 : ZMod 450601) ≠ 0 := by decide
theorem hpExp450601 : ¬ 450601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450617 : Nat.Prime 450617 := by norm_num
theorem hc1450617 : (K28Cubic.c1 : ZMod 450617) ≠ 0 := by decide
theorem hpExp450617 : ¬ 450617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450641 : Nat.Prime 450641 := by norm_num
theorem hc1450641 : (K28Cubic.c1 : ZMod 450641) ≠ 0 := by decide
theorem hpExp450641 : ¬ 450641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450643 : Nat.Prime 450643 := by norm_num
theorem hc1450643 : (K28Cubic.c1 : ZMod 450643) ≠ 0 := by decide
theorem hpExp450643 : ¬ 450643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450677 : Nat.Prime 450677 := by norm_num
theorem hc1450677 : (K28Cubic.c1 : ZMod 450677) ≠ 0 := by decide
theorem hpExp450677 : ¬ 450677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450707 : Nat.Prime 450707 := by norm_num
theorem hc1450707 : (K28Cubic.c1 : ZMod 450707) ≠ 0 := by decide
theorem hpExp450707 : ¬ 450707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450767 : Nat.Prime 450767 := by norm_num
theorem hc1450767 : (K28Cubic.c1 : ZMod 450767) ≠ 0 := by decide
theorem hpExp450767 : ¬ 450767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450799 : Nat.Prime 450799 := by norm_num
theorem hc1450799 : (K28Cubic.c1 : ZMod 450799) ≠ 0 := by decide
theorem hpExp450799 : ¬ 450799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450803 : Nat.Prime 450803 := by norm_num
theorem hc1450803 : (K28Cubic.c1 : ZMod 450803) ≠ 0 := by decide
theorem hpExp450803 : ¬ 450803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450809 : Nat.Prime 450809 := by norm_num
theorem hc1450809 : (K28Cubic.c1 : ZMod 450809) ≠ 0 := by decide
theorem hpExp450809 : ¬ 450809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450811 : Nat.Prime 450811 := by norm_num
theorem hc1450811 : (K28Cubic.c1 : ZMod 450811) ≠ 0 := by decide
theorem hpExp450811 : ¬ 450811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450817 : Nat.Prime 450817 := by norm_num
theorem hc1450817 : (K28Cubic.c1 : ZMod 450817) ≠ 0 := by decide
theorem hpExp450817 : ¬ 450817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450829 : Nat.Prime 450829 := by norm_num
theorem hc1450829 : (K28Cubic.c1 : ZMod 450829) ≠ 0 := by decide
theorem hpExp450829 : ¬ 450829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450839 : Nat.Prime 450839 := by norm_num
theorem hc1450839 : (K28Cubic.c1 : ZMod 450839) ≠ 0 := by decide
theorem hpExp450839 : ¬ 450839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450847 : Nat.Prime 450847 := by norm_num
theorem hc1450847 : (K28Cubic.c1 : ZMod 450847) ≠ 0 := by decide
theorem hpExp450847 : ¬ 450847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450881 : Nat.Prime 450881 := by norm_num
theorem hc1450881 : (K28Cubic.c1 : ZMod 450881) ≠ 0 := by decide
theorem hpExp450881 : ¬ 450881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450887 : Nat.Prime 450887 := by norm_num
theorem hc1450887 : (K28Cubic.c1 : ZMod 450887) ≠ 0 := by decide
theorem hpExp450887 : ¬ 450887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450893 : Nat.Prime 450893 := by norm_num
theorem hc1450893 : (K28Cubic.c1 : ZMod 450893) ≠ 0 := by decide
theorem hpExp450893 : ¬ 450893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450913 : Nat.Prime 450913 := by norm_num
theorem hc1450913 : (K28Cubic.c1 : ZMod 450913) ≠ 0 := by decide
theorem hpExp450913 : ¬ 450913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450917 : Nat.Prime 450917 := by norm_num
theorem hc1450917 : (K28Cubic.c1 : ZMod 450917) ≠ 0 := by decide
theorem hpExp450917 : ¬ 450917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450943 : Nat.Prime 450943 := by norm_num
theorem hc1450943 : (K28Cubic.c1 : ZMod 450943) ≠ 0 := by decide
theorem hpExp450943 : ¬ 450943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450949 : Nat.Prime 450949 := by norm_num
theorem hc1450949 : (K28Cubic.c1 : ZMod 450949) ≠ 0 := by decide
theorem hpExp450949 : ¬ 450949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450971 : Nat.Prime 450971 := by norm_num
theorem hc1450971 : (K28Cubic.c1 : ZMod 450971) ≠ 0 := by decide
theorem hpExp450971 : ¬ 450971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450991 : Nat.Prime 450991 := by norm_num
theorem hc1450991 : (K28Cubic.c1 : ZMod 450991) ≠ 0 := by decide
theorem hpExp450991 : ¬ 450991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451039 : Nat.Prime 451039 := by norm_num
theorem hc1451039 : (K28Cubic.c1 : ZMod 451039) ≠ 0 := by decide
theorem hpExp451039 : ¬ 451039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451051 : Nat.Prime 451051 := by norm_num
theorem hc1451051 : (K28Cubic.c1 : ZMod 451051) ≠ 0 := by decide
theorem hpExp451051 : ¬ 451051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451057 : Nat.Prime 451057 := by norm_num
theorem hc1451057 : (K28Cubic.c1 : ZMod 451057) ≠ 0 := by decide
theorem hpExp451057 : ¬ 451057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451069 : Nat.Prime 451069 := by norm_num
theorem hc1451069 : (K28Cubic.c1 : ZMod 451069) ≠ 0 := by decide
theorem hpExp451069 : ¬ 451069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451093 : Nat.Prime 451093 := by norm_num
theorem hc1451093 : (K28Cubic.c1 : ZMod 451093) ≠ 0 := by decide
theorem hpExp451093 : ¬ 451093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451097 : Nat.Prime 451097 := by norm_num
theorem hc1451097 : (K28Cubic.c1 : ZMod 451097) ≠ 0 := by decide
theorem hpExp451097 : ¬ 451097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451103 : Nat.Prime 451103 := by norm_num
theorem hc1451103 : (K28Cubic.c1 : ZMod 451103) ≠ 0 := by decide
theorem hpExp451103 : ¬ 451103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451177 : Nat.Prime 451177 := by norm_num
theorem hc1451177 : (K28Cubic.c1 : ZMod 451177) ≠ 0 := by decide
theorem hpExp451177 : ¬ 451177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451181 : Nat.Prime 451181 := by norm_num
theorem hc1451181 : (K28Cubic.c1 : ZMod 451181) ≠ 0 := by decide
theorem hpExp451181 : ¬ 451181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451183 : Nat.Prime 451183 := by norm_num
theorem hc1451183 : (K28Cubic.c1 : ZMod 451183) ≠ 0 := by decide
theorem hpExp451183 : ¬ 451183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451201 : Nat.Prime 451201 := by norm_num
theorem hc1451201 : (K28Cubic.c1 : ZMod 451201) ≠ 0 := by decide
theorem hpExp451201 : ¬ 451201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451279 : Nat.Prime 451279 := by norm_num
theorem hc1451279 : (K28Cubic.c1 : ZMod 451279) ≠ 0 := by decide
theorem hpExp451279 : ¬ 451279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451301 : Nat.Prime 451301 := by norm_num
theorem hc1451301 : (K28Cubic.c1 : ZMod 451301) ≠ 0 := by decide
theorem hpExp451301 : ¬ 451301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451303 : Nat.Prime 451303 := by norm_num
theorem hc1451303 : (K28Cubic.c1 : ZMod 451303) ≠ 0 := by decide
theorem hpExp451303 : ¬ 451303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451309 : Nat.Prime 451309 := by norm_num
theorem hc1451309 : (K28Cubic.c1 : ZMod 451309) ≠ 0 := by decide
theorem hpExp451309 : ¬ 451309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451313 : Nat.Prime 451313 := by norm_num
theorem hc1451313 : (K28Cubic.c1 : ZMod 451313) ≠ 0 := by decide
theorem hpExp451313 : ¬ 451313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451337 : Nat.Prime 451337 := by norm_num
theorem hc1451337 : (K28Cubic.c1 : ZMod 451337) ≠ 0 := by decide
theorem hpExp451337 : ¬ 451337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451343 : Nat.Prime 451343 := by norm_num
theorem hc1451343 : (K28Cubic.c1 : ZMod 451343) ≠ 0 := by decide
theorem hpExp451343 : ¬ 451343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451387 : Nat.Prime 451387 := by norm_num
theorem hc1451387 : (K28Cubic.c1 : ZMod 451387) ≠ 0 := by decide
theorem hpExp451387 : ¬ 451387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451441 : Nat.Prime 451441 := by norm_num
theorem hc1451441 : (K28Cubic.c1 : ZMod 451441) ≠ 0 := by decide
theorem hpExp451441 : ¬ 451441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451499 : Nat.Prime 451499 := by norm_num
theorem hc1451499 : (K28Cubic.c1 : ZMod 451499) ≠ 0 := by decide
theorem hpExp451499 : ¬ 451499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451519 : Nat.Prime 451519 := by norm_num
theorem hc1451519 : (K28Cubic.c1 : ZMod 451519) ≠ 0 := by decide
theorem hpExp451519 : ¬ 451519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451541 : Nat.Prime 451541 := by norm_num
theorem hc1451541 : (K28Cubic.c1 : ZMod 451541) ≠ 0 := by decide
theorem hpExp451541 : ¬ 451541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451547 : Nat.Prime 451547 := by norm_num
theorem hc1451547 : (K28Cubic.c1 : ZMod 451547) ≠ 0 := by decide
theorem hpExp451547 : ¬ 451547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451609 : Nat.Prime 451609 := by norm_num
theorem hc1451609 : (K28Cubic.c1 : ZMod 451609) ≠ 0 := by decide
theorem hpExp451609 : ¬ 451609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451657 : Nat.Prime 451657 := by norm_num
theorem hc1451657 : (K28Cubic.c1 : ZMod 451657) ≠ 0 := by decide
theorem hpExp451657 : ¬ 451657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451669 : Nat.Prime 451669 := by norm_num
theorem hc1451669 : (K28Cubic.c1 : ZMod 451669) ≠ 0 := by decide
theorem hpExp451669 : ¬ 451669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451691 : Nat.Prime 451691 := by norm_num
theorem hc1451691 : (K28Cubic.c1 : ZMod 451691) ≠ 0 := by decide
theorem hpExp451691 : ¬ 451691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451709 : Nat.Prime 451709 := by norm_num
theorem hc1451709 : (K28Cubic.c1 : ZMod 451709) ≠ 0 := by decide
theorem hpExp451709 : ¬ 451709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451723 : Nat.Prime 451723 := by norm_num
theorem hc1451723 : (K28Cubic.c1 : ZMod 451723) ≠ 0 := by decide
theorem hpExp451723 : ¬ 451723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451747 : Nat.Prime 451747 := by norm_num
theorem hc1451747 : (K28Cubic.c1 : ZMod 451747) ≠ 0 := by decide
theorem hpExp451747 : ¬ 451747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451753 : Nat.Prime 451753 := by norm_num
theorem hc1451753 : (K28Cubic.c1 : ZMod 451753) ≠ 0 := by decide
theorem hpExp451753 : ¬ 451753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451771 : Nat.Prime 451771 := by norm_num
theorem hc1451771 : (K28Cubic.c1 : ZMod 451771) ≠ 0 := by decide
theorem hpExp451771 : ¬ 451771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451783 : Nat.Prime 451783 := by norm_num
theorem hc1451783 : (K28Cubic.c1 : ZMod 451783) ≠ 0 := by decide
theorem hpExp451783 : ¬ 451783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451793 : Nat.Prime 451793 := by norm_num
theorem hc1451793 : (K28Cubic.c1 : ZMod 451793) ≠ 0 := by decide
theorem hpExp451793 : ¬ 451793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451799 : Nat.Prime 451799 := by norm_num
theorem hc1451799 : (K28Cubic.c1 : ZMod 451799) ≠ 0 := by decide
theorem hpExp451799 : ¬ 451799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451823 : Nat.Prime 451823 := by norm_num
theorem hc1451823 : (K28Cubic.c1 : ZMod 451823) ≠ 0 := by decide
theorem hpExp451823 : ¬ 451823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451831 : Nat.Prime 451831 := by norm_num
theorem hc1451831 : (K28Cubic.c1 : ZMod 451831) ≠ 0 := by decide
theorem hpExp451831 : ¬ 451831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451837 : Nat.Prime 451837 := by norm_num
theorem hc1451837 : (K28Cubic.c1 : ZMod 451837) ≠ 0 := by decide
theorem hpExp451837 : ¬ 451837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451859 : Nat.Prime 451859 := by norm_num
theorem hc1451859 : (K28Cubic.c1 : ZMod 451859) ≠ 0 := by decide
theorem hpExp451859 : ¬ 451859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451901 : Nat.Prime 451901 := by norm_num
theorem hc1451901 : (K28Cubic.c1 : ZMod 451901) ≠ 0 := by decide
theorem hpExp451901 : ¬ 451901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451903 : Nat.Prime 451903 := by norm_num
theorem hc1451903 : (K28Cubic.c1 : ZMod 451903) ≠ 0 := by decide
theorem hpExp451903 : ¬ 451903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451909 : Nat.Prime 451909 := by norm_num
theorem hc1451909 : (K28Cubic.c1 : ZMod 451909) ≠ 0 := by decide
theorem hpExp451909 : ¬ 451909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451921 : Nat.Prime 451921 := by norm_num
theorem hc1451921 : (K28Cubic.c1 : ZMod 451921) ≠ 0 := by decide
theorem hpExp451921 : ¬ 451921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451933 : Nat.Prime 451933 := by norm_num
theorem hc1451933 : (K28Cubic.c1 : ZMod 451933) ≠ 0 := by decide
theorem hpExp451933 : ¬ 451933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451937 : Nat.Prime 451937 := by norm_num
theorem hc1451937 : (K28Cubic.c1 : ZMod 451937) ≠ 0 := by decide
theorem hpExp451937 : ¬ 451937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451961 : Nat.Prime 451961 := by norm_num
theorem hc1451961 : (K28Cubic.c1 : ZMod 451961) ≠ 0 := by decide
theorem hpExp451961 : ¬ 451961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451967 : Nat.Prime 451967 := by norm_num
theorem hc1451967 : (K28Cubic.c1 : ZMod 451967) ≠ 0 := by decide
theorem hpExp451967 : ¬ 451967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp451987 : Nat.Prime 451987 := by norm_num
theorem hc1451987 : (K28Cubic.c1 : ZMod 451987) ≠ 0 := by decide
theorem hpExp451987 : ¬ 451987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 451987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452009 : Nat.Prime 452009 := by norm_num
theorem hc1452009 : (K28Cubic.c1 : ZMod 452009) ≠ 0 := by decide
theorem hpExp452009 : ¬ 452009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452033 : Nat.Prime 452033 := by norm_num
theorem hc1452033 : (K28Cubic.c1 : ZMod 452033) ≠ 0 := by decide
theorem hpExp452033 : ¬ 452033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452041 : Nat.Prime 452041 := by norm_num
theorem hc1452041 : (K28Cubic.c1 : ZMod 452041) ≠ 0 := by decide
theorem hpExp452041 : ¬ 452041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452077 : Nat.Prime 452077 := by norm_num
theorem hc1452077 : (K28Cubic.c1 : ZMod 452077) ≠ 0 := by decide
theorem hpExp452077 : ¬ 452077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452083 : Nat.Prime 452083 := by norm_num
theorem hc1452083 : (K28Cubic.c1 : ZMod 452083) ≠ 0 := by decide
theorem hpExp452083 : ¬ 452083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452087 : Nat.Prime 452087 := by norm_num
theorem hc1452087 : (K28Cubic.c1 : ZMod 452087) ≠ 0 := by decide
theorem hpExp452087 : ¬ 452087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452131 : Nat.Prime 452131 := by norm_num
theorem hc1452131 : (K28Cubic.c1 : ZMod 452131) ≠ 0 := by decide
theorem hpExp452131 : ¬ 452131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452159 : Nat.Prime 452159 := by norm_num
theorem hc1452159 : (K28Cubic.c1 : ZMod 452159) ≠ 0 := by decide
theorem hpExp452159 : ¬ 452159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452171 : Nat.Prime 452171 := by norm_num
theorem hc1452171 : (K28Cubic.c1 : ZMod 452171) ≠ 0 := by decide
theorem hpExp452171 : ¬ 452171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452191 : Nat.Prime 452191 := by norm_num
theorem hc1452191 : (K28Cubic.c1 : ZMod 452191) ≠ 0 := by decide
theorem hpExp452191 : ¬ 452191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452213 : Nat.Prime 452213 := by norm_num
theorem hc1452213 : (K28Cubic.c1 : ZMod 452213) ≠ 0 := by decide
theorem hpExp452213 : ¬ 452213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452233 : Nat.Prime 452233 := by norm_num
theorem hc1452233 : (K28Cubic.c1 : ZMod 452233) ≠ 0 := by decide
theorem hpExp452233 : ¬ 452233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452239 : Nat.Prime 452239 := by norm_num
theorem hc1452239 : (K28Cubic.c1 : ZMod 452239) ≠ 0 := by decide
theorem hpExp452239 : ¬ 452239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452269 : Nat.Prime 452269 := by norm_num
theorem hc1452269 : (K28Cubic.c1 : ZMod 452269) ≠ 0 := by decide
theorem hpExp452269 : ¬ 452269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452279 : Nat.Prime 452279 := by norm_num
theorem hc1452279 : (K28Cubic.c1 : ZMod 452279) ≠ 0 := by decide
theorem hpExp452279 : ¬ 452279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452293 : Nat.Prime 452293 := by norm_num
theorem hc1452293 : (K28Cubic.c1 : ZMod 452293) ≠ 0 := by decide
theorem hpExp452293 : ¬ 452293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452297 : Nat.Prime 452297 := by norm_num
theorem hc1452297 : (K28Cubic.c1 : ZMod 452297) ≠ 0 := by decide
theorem hpExp452297 : ¬ 452297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452329 : Nat.Prime 452329 := by norm_num
theorem hc1452329 : (K28Cubic.c1 : ZMod 452329) ≠ 0 := by decide
theorem hpExp452329 : ¬ 452329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452363 : Nat.Prime 452363 := by norm_num
theorem hc1452363 : (K28Cubic.c1 : ZMod 452363) ≠ 0 := by decide
theorem hpExp452363 : ¬ 452363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452393 : Nat.Prime 452393 := by norm_num
theorem hc1452393 : (K28Cubic.c1 : ZMod 452393) ≠ 0 := by decide
theorem hpExp452393 : ¬ 452393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452497 : Nat.Prime 452497 := by norm_num
theorem hc1452497 : (K28Cubic.c1 : ZMod 452497) ≠ 0 := by decide
theorem hpExp452497 : ¬ 452497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452519 : Nat.Prime 452519 := by norm_num
theorem hc1452519 : (K28Cubic.c1 : ZMod 452519) ≠ 0 := by decide
theorem hpExp452519 : ¬ 452519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452531 : Nat.Prime 452531 := by norm_num
theorem hc1452531 : (K28Cubic.c1 : ZMod 452531) ≠ 0 := by decide
theorem hpExp452531 : ¬ 452531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452537 : Nat.Prime 452537 := by norm_num
theorem hc1452537 : (K28Cubic.c1 : ZMod 452537) ≠ 0 := by decide
theorem hpExp452537 : ¬ 452537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452579 : Nat.Prime 452579 := by norm_num
theorem hc1452579 : (K28Cubic.c1 : ZMod 452579) ≠ 0 := by decide
theorem hpExp452579 : ¬ 452579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452587 : Nat.Prime 452587 := by norm_num
theorem hc1452587 : (K28Cubic.c1 : ZMod 452587) ≠ 0 := by decide
theorem hpExp452587 : ¬ 452587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452597 : Nat.Prime 452597 := by norm_num
theorem hc1452597 : (K28Cubic.c1 : ZMod 452597) ≠ 0 := by decide
theorem hpExp452597 : ¬ 452597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452611 : Nat.Prime 452611 := by norm_num
theorem hc1452611 : (K28Cubic.c1 : ZMod 452611) ≠ 0 := by decide
theorem hpExp452611 : ¬ 452611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452671 : Nat.Prime 452671 := by norm_num
theorem hc1452671 : (K28Cubic.c1 : ZMod 452671) ≠ 0 := by decide
theorem hpExp452671 : ¬ 452671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452687 : Nat.Prime 452687 := by norm_num
theorem hc1452687 : (K28Cubic.c1 : ZMod 452687) ≠ 0 := by decide
theorem hpExp452687 : ¬ 452687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452689 : Nat.Prime 452689 := by norm_num
theorem hc1452689 : (K28Cubic.c1 : ZMod 452689) ≠ 0 := by decide
theorem hpExp452689 : ¬ 452689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452701 : Nat.Prime 452701 := by norm_num
theorem hc1452701 : (K28Cubic.c1 : ZMod 452701) ≠ 0 := by decide
theorem hpExp452701 : ¬ 452701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452731 : Nat.Prime 452731 := by norm_num
theorem hc1452731 : (K28Cubic.c1 : ZMod 452731) ≠ 0 := by decide
theorem hpExp452731 : ¬ 452731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452773 : Nat.Prime 452773 := by norm_num
theorem hc1452773 : (K28Cubic.c1 : ZMod 452773) ≠ 0 := by decide
theorem hpExp452773 : ¬ 452773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452797 : Nat.Prime 452797 := by norm_num
theorem hc1452797 : (K28Cubic.c1 : ZMod 452797) ≠ 0 := by decide
theorem hpExp452797 : ¬ 452797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452831 : Nat.Prime 452831 := by norm_num
theorem hc1452831 : (K28Cubic.c1 : ZMod 452831) ≠ 0 := by decide
theorem hpExp452831 : ¬ 452831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452857 : Nat.Prime 452857 := by norm_num
theorem hc1452857 : (K28Cubic.c1 : ZMod 452857) ≠ 0 := by decide
theorem hpExp452857 : ¬ 452857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452873 : Nat.Prime 452873 := by norm_num
theorem hc1452873 : (K28Cubic.c1 : ZMod 452873) ≠ 0 := by decide
theorem hpExp452873 : ¬ 452873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452923 : Nat.Prime 452923 := by norm_num
theorem hc1452923 : (K28Cubic.c1 : ZMod 452923) ≠ 0 := by decide
theorem hpExp452923 : ¬ 452923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452983 : Nat.Prime 452983 := by norm_num
theorem hc1452983 : (K28Cubic.c1 : ZMod 452983) ≠ 0 := by decide
theorem hpExp452983 : ¬ 452983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp452989 : Nat.Prime 452989 := by norm_num
theorem hc1452989 : (K28Cubic.c1 : ZMod 452989) ≠ 0 := by decide
theorem hpExp452989 : ¬ 452989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 452989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453023 : Nat.Prime 453023 := by norm_num
theorem hc1453023 : (K28Cubic.c1 : ZMod 453023) ≠ 0 := by decide
theorem hpExp453023 : ¬ 453023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453029 : Nat.Prime 453029 := by norm_num
theorem hc1453029 : (K28Cubic.c1 : ZMod 453029) ≠ 0 := by decide
theorem hpExp453029 : ¬ 453029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453053 : Nat.Prime 453053 := by norm_num
theorem hc1453053 : (K28Cubic.c1 : ZMod 453053) ≠ 0 := by decide
theorem hpExp453053 : ¬ 453053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453073 : Nat.Prime 453073 := by norm_num
theorem hc1453073 : (K28Cubic.c1 : ZMod 453073) ≠ 0 := by decide
theorem hpExp453073 : ¬ 453073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453107 : Nat.Prime 453107 := by norm_num
theorem hc1453107 : (K28Cubic.c1 : ZMod 453107) ≠ 0 := by decide
theorem hpExp453107 : ¬ 453107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453119 : Nat.Prime 453119 := by norm_num
theorem hc1453119 : (K28Cubic.c1 : ZMod 453119) ≠ 0 := by decide
theorem hpExp453119 : ¬ 453119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453133 : Nat.Prime 453133 := by norm_num
theorem hc1453133 : (K28Cubic.c1 : ZMod 453133) ≠ 0 := by decide
theorem hpExp453133 : ¬ 453133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453137 : Nat.Prime 453137 := by norm_num
theorem hc1453137 : (K28Cubic.c1 : ZMod 453137) ≠ 0 := by decide
theorem hpExp453137 : ¬ 453137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453143 : Nat.Prime 453143 := by norm_num
theorem hc1453143 : (K28Cubic.c1 : ZMod 453143) ≠ 0 := by decide
theorem hpExp453143 : ¬ 453143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453157 : Nat.Prime 453157 := by norm_num
theorem hc1453157 : (K28Cubic.c1 : ZMod 453157) ≠ 0 := by decide
theorem hpExp453157 : ¬ 453157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453161 : Nat.Prime 453161 := by norm_num
theorem hc1453161 : (K28Cubic.c1 : ZMod 453161) ≠ 0 := by decide
theorem hpExp453161 : ¬ 453161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453197 : Nat.Prime 453197 := by norm_num
theorem hc1453197 : (K28Cubic.c1 : ZMod 453197) ≠ 0 := by decide
theorem hpExp453197 : ¬ 453197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453199 : Nat.Prime 453199 := by norm_num
theorem hc1453199 : (K28Cubic.c1 : ZMod 453199) ≠ 0 := by decide
theorem hpExp453199 : ¬ 453199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453209 : Nat.Prime 453209 := by norm_num
theorem hc1453209 : (K28Cubic.c1 : ZMod 453209) ≠ 0 := by decide
theorem hpExp453209 : ¬ 453209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453217 : Nat.Prime 453217 := by norm_num
theorem hc1453217 : (K28Cubic.c1 : ZMod 453217) ≠ 0 := by decide
theorem hpExp453217 : ¬ 453217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453227 : Nat.Prime 453227 := by norm_num
theorem hc1453227 : (K28Cubic.c1 : ZMod 453227) ≠ 0 := by decide
theorem hpExp453227 : ¬ 453227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453239 : Nat.Prime 453239 := by norm_num
theorem hc1453239 : (K28Cubic.c1 : ZMod 453239) ≠ 0 := by decide
theorem hpExp453239 : ¬ 453239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453247 : Nat.Prime 453247 := by norm_num
theorem hc1453247 : (K28Cubic.c1 : ZMod 453247) ≠ 0 := by decide
theorem hpExp453247 : ¬ 453247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453301 : Nat.Prime 453301 := by norm_num
theorem hc1453301 : (K28Cubic.c1 : ZMod 453301) ≠ 0 := by decide
theorem hpExp453301 : ¬ 453301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453311 : Nat.Prime 453311 := by norm_num
theorem hc1453311 : (K28Cubic.c1 : ZMod 453311) ≠ 0 := by decide
theorem hpExp453311 : ¬ 453311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453329 : Nat.Prime 453329 := by norm_num
theorem hc1453329 : (K28Cubic.c1 : ZMod 453329) ≠ 0 := by decide
theorem hpExp453329 : ¬ 453329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453347 : Nat.Prime 453347 := by norm_num
theorem hc1453347 : (K28Cubic.c1 : ZMod 453347) ≠ 0 := by decide
theorem hpExp453347 : ¬ 453347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453371 : Nat.Prime 453371 := by norm_num
theorem hc1453371 : (K28Cubic.c1 : ZMod 453371) ≠ 0 := by decide
theorem hpExp453371 : ¬ 453371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453377 : Nat.Prime 453377 := by norm_num
theorem hc1453377 : (K28Cubic.c1 : ZMod 453377) ≠ 0 := by decide
theorem hpExp453377 : ¬ 453377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453451 : Nat.Prime 453451 := by norm_num
theorem hc1453451 : (K28Cubic.c1 : ZMod 453451) ≠ 0 := by decide
theorem hpExp453451 : ¬ 453451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453461 : Nat.Prime 453461 := by norm_num
theorem hc1453461 : (K28Cubic.c1 : ZMod 453461) ≠ 0 := by decide
theorem hpExp453461 : ¬ 453461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453527 : Nat.Prime 453527 := by norm_num
theorem hc1453527 : (K28Cubic.c1 : ZMod 453527) ≠ 0 := by decide
theorem hpExp453527 : ¬ 453527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453553 : Nat.Prime 453553 := by norm_num
theorem hc1453553 : (K28Cubic.c1 : ZMod 453553) ≠ 0 := by decide
theorem hpExp453553 : ¬ 453553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453569 : Nat.Prime 453569 := by norm_num
theorem hc1453569 : (K28Cubic.c1 : ZMod 453569) ≠ 0 := by decide
theorem hpExp453569 : ¬ 453569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453599 : Nat.Prime 453599 := by norm_num
theorem hc1453599 : (K28Cubic.c1 : ZMod 453599) ≠ 0 := by decide
theorem hpExp453599 : ¬ 453599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453601 : Nat.Prime 453601 := by norm_num
theorem hc1453601 : (K28Cubic.c1 : ZMod 453601) ≠ 0 := by decide
theorem hpExp453601 : ¬ 453601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp453617 : Nat.Prime 453617 := by norm_num
theorem hc1453617 : (K28Cubic.c1 : ZMod 453617) ≠ 0 := by decide
theorem hpExp453617 : ¬ 453617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 453617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block37632

/-- Raw-root certificates 37632 through 37887; original columns are stored explicitly. -/
def cert37632 : Fin 256 → RootCert := ![
  { original := ⟨37649, by norm_num⟩, p := 450311, hp := Block37632.hp450311, r := 167891, t := 170412, hrt := by decide, hc1 := Block37632.hc1450311, hpExp := Block37632.hpExp450311, ht := by decide },
  { original := ⟨37650, by norm_num⟩, p := 450311, hp := Block37632.hp450311, r := 245733, t := 259070, hrt := by decide, hc1 := Block37632.hc1450311, hpExp := Block37632.hpExp450311, ht := by decide },
  { original := ⟨37651, by norm_num⟩, p := 450343, hp := Block37632.hp450343, r := 40757, t := 151386, hrt := by decide, hc1 := Block37632.hc1450343, hpExp := Block37632.hpExp450343, ht := by decide },
  { original := ⟨37652, by norm_num⟩, p := 450361, hp := Block37632.hp450361, r := 114927, t := 252958, hrt := by decide, hc1 := Block37632.hc1450361, hpExp := Block37632.hpExp450361, ht := by decide },
  { original := ⟨37653, by norm_num⟩, p := 450367, hp := Block37632.hp450367, r := 113714, t := 65993, hrt := by decide, hc1 := Block37632.hc1450367, hpExp := Block37632.hpExp450367, ht := by decide },
  { original := ⟨37654, by norm_num⟩, p := 450377, hp := Block37632.hp450377, r := 372848, t := 186129, hrt := by decide, hc1 := Block37632.hc1450377, hpExp := Block37632.hpExp450377, ht := by decide },
  { original := ⟨37655, by norm_num⟩, p := 450383, hp := Block37632.hp450383, r := 120837, t := 169987, hrt := by decide, hc1 := Block37632.hc1450383, hpExp := Block37632.hpExp450383, ht := by decide },
  { original := ⟨37656, by norm_num⟩, p := 450391, hp := Block37632.hp450391, r := 65396, t := 215692, hrt := by decide, hc1 := Block37632.hc1450391, hpExp := Block37632.hpExp450391, ht := by decide },
  { original := ⟨37657, by norm_num⟩, p := 450403, hp := Block37632.hp450403, r := 359337, t := 337705, hrt := by decide, hc1 := Block37632.hc1450403, hpExp := Block37632.hpExp450403, ht := by decide },
  { original := ⟨37658, by norm_num⟩, p := 450413, hp := Block37632.hp450413, r := 292836, t := 223129, hrt := by decide, hc1 := Block37632.hc1450413, hpExp := Block37632.hpExp450413, ht := by decide },
  { original := ⟨37659, by norm_num⟩, p := 450413, hp := Block37632.hp450413, r := 387979, t := 129827, hrt := by decide, hc1 := Block37632.hc1450413, hpExp := Block37632.hpExp450413, ht := by decide },
  { original := ⟨37660, by norm_num⟩, p := 450413, hp := Block37632.hp450413, r := 413061, t := 97457, hrt := by decide, hc1 := Block37632.hc1450413, hpExp := Block37632.hpExp450413, ht := by decide },
  { original := ⟨37661, by norm_num⟩, p := 450421, hp := Block37632.hp450421, r := 336136, t := 63784, hrt := by decide, hc1 := Block37632.hc1450421, hpExp := Block37632.hpExp450421, ht := by decide },
  { original := ⟨37662, by norm_num⟩, p := 450431, hp := Block37632.hp450431, r := 35692, t := 446032, hrt := by decide, hc1 := Block37632.hc1450431, hpExp := Block37632.hpExp450431, ht := by decide },
  { original := ⟨37663, by norm_num⟩, p := 450431, hp := Block37632.hp450431, r := 133961, t := 62105, hrt := by decide, hc1 := Block37632.hc1450431, hpExp := Block37632.hpExp450431, ht := by decide },
  { original := ⟨37664, by norm_num⟩, p := 450431, hp := Block37632.hp450431, r := 140993, t := 392725, hrt := by decide, hc1 := Block37632.hc1450431, hpExp := Block37632.hpExp450431, ht := by decide },
  { original := ⟨37665, by norm_num⟩, p := 450479, hp := Block37632.hp450479, r := 408404, t := 259467, hrt := by decide, hc1 := Block37632.hc1450479, hpExp := Block37632.hpExp450479, ht := by decide },
  { original := ⟨37666, by norm_num⟩, p := 450481, hp := Block37632.hp450481, r := 399460, t := 67914, hrt := by decide, hc1 := Block37632.hc1450481, hpExp := Block37632.hpExp450481, ht := by decide },
  { original := ⟨37667, by norm_num⟩, p := 450493, hp := Block37632.hp450493, r := 156144, t := 431883, hrt := by decide, hc1 := Block37632.hc1450493, hpExp := Block37632.hpExp450493, ht := by decide },
  { original := ⟨37668, by norm_num⟩, p := 450533, hp := Block37632.hp450533, r := 265875, t := 9636, hrt := by decide, hc1 := Block37632.hc1450533, hpExp := Block37632.hpExp450533, ht := by decide },
  { original := ⟨37669, by norm_num⟩, p := 450533, hp := Block37632.hp450533, r := 267540, t := 333416, hrt := by decide, hc1 := Block37632.hc1450533, hpExp := Block37632.hpExp450533, ht := by decide },
  { original := ⟨37670, by norm_num⟩, p := 450533, hp := Block37632.hp450533, r := 334498, t := 107481, hrt := by decide, hc1 := Block37632.hc1450533, hpExp := Block37632.hpExp450533, ht := by decide },
  { original := ⟨37671, by norm_num⟩, p := 450563, hp := Block37632.hp450563, r := 39389, t := 374480, hrt := by decide, hc1 := Block37632.hc1450563, hpExp := Block37632.hpExp450563, ht := by decide },
  { original := ⟨37672, by norm_num⟩, p := 450563, hp := Block37632.hp450563, r := 275639, t := 285510, hrt := by decide, hc1 := Block37632.hc1450563, hpExp := Block37632.hpExp450563, ht := by decide },
  { original := ⟨37673, by norm_num⟩, p := 450563, hp := Block37632.hp450563, r := 445580, t := 241136, hrt := by decide, hc1 := Block37632.hc1450563, hpExp := Block37632.hpExp450563, ht := by decide },
  { original := ⟨37674, by norm_num⟩, p := 450581, hp := Block37632.hp450581, r := 157, t := 308980, hrt := by decide, hc1 := Block37632.hc1450581, hpExp := Block37632.hpExp450581, ht := by decide },
  { original := ⟨37675, by norm_num⟩, p := 450581, hp := Block37632.hp450581, r := 182092, t := 123122, hrt := by decide, hc1 := Block37632.hc1450581, hpExp := Block37632.hpExp450581, ht := by decide },
  { original := ⟨37676, by norm_num⟩, p := 450581, hp := Block37632.hp450581, r := 423050, t := 18479, hrt := by decide, hc1 := Block37632.hc1450581, hpExp := Block37632.hpExp450581, ht := by decide },
  { original := ⟨37677, by norm_num⟩, p := 450601, hp := Block37632.hp450601, r := 39810, t := 293327, hrt := by decide, hc1 := Block37632.hc1450601, hpExp := Block37632.hpExp450601, ht := by decide },
  { original := ⟨37678, by norm_num⟩, p := 450617, hp := Block37632.hp450617, r := 11727, t := 411804, hrt := by decide, hc1 := Block37632.hc1450617, hpExp := Block37632.hpExp450617, ht := by decide },
  { original := ⟨37679, by norm_num⟩, p := 450641, hp := Block37632.hp450641, r := 401637, t := 443736, hrt := by decide, hc1 := Block37632.hc1450641, hpExp := Block37632.hpExp450641, ht := by decide },
  { original := ⟨37680, by norm_num⟩, p := 450643, hp := Block37632.hp450643, r := 350447, t := 7875, hrt := by decide, hc1 := Block37632.hc1450643, hpExp := Block37632.hpExp450643, ht := by decide },
  { original := ⟨37681, by norm_num⟩, p := 450677, hp := Block37632.hp450677, r := 17672, t := 165569, hrt := by decide, hc1 := Block37632.hc1450677, hpExp := Block37632.hpExp450677, ht := by decide },
  { original := ⟨37682, by norm_num⟩, p := 450677, hp := Block37632.hp450677, r := 208737, t := 415867, hrt := by decide, hc1 := Block37632.hc1450677, hpExp := Block37632.hpExp450677, ht := by decide },
  { original := ⟨37683, by norm_num⟩, p := 450677, hp := Block37632.hp450677, r := 272292, t := 319918, hrt := by decide, hc1 := Block37632.hc1450677, hpExp := Block37632.hpExp450677, ht := by decide },
  { original := ⟨37684, by norm_num⟩, p := 450707, hp := Block37632.hp450707, r := 112473, t := 129433, hrt := by decide, hc1 := Block37632.hc1450707, hpExp := Block37632.hpExp450707, ht := by decide },
  { original := ⟨37685, by norm_num⟩, p := 450707, hp := Block37632.hp450707, r := 368009, t := 171393, hrt := by decide, hc1 := Block37632.hc1450707, hpExp := Block37632.hpExp450707, ht := by decide },
  { original := ⟨37686, by norm_num⟩, p := 450707, hp := Block37632.hp450707, r := 439540, t := 149881, hrt := by decide, hc1 := Block37632.hc1450707, hpExp := Block37632.hpExp450707, ht := by decide },
  { original := ⟨37687, by norm_num⟩, p := 450767, hp := Block37632.hp450767, r := 341114, t := 416700, hrt := by decide, hc1 := Block37632.hc1450767, hpExp := Block37632.hpExp450767, ht := by decide },
  { original := ⟨37688, by norm_num⟩, p := 450799, hp := Block37632.hp450799, r := 201553, t := 150502, hrt := by decide, hc1 := Block37632.hc1450799, hpExp := Block37632.hpExp450799, ht := by decide },
  { original := ⟨37689, by norm_num⟩, p := 450799, hp := Block37632.hp450799, r := 323328, t := 315862, hrt := by decide, hc1 := Block37632.hc1450799, hpExp := Block37632.hpExp450799, ht := by decide },
  { original := ⟨37690, by norm_num⟩, p := 450799, hp := Block37632.hp450799, r := 430265, t := 435234, hrt := by decide, hc1 := Block37632.hc1450799, hpExp := Block37632.hpExp450799, ht := by decide },
  { original := ⟨37691, by norm_num⟩, p := 450803, hp := Block37632.hp450803, r := 113114, t := 201970, hrt := by decide, hc1 := Block37632.hc1450803, hpExp := Block37632.hpExp450803, ht := by decide },
  { original := ⟨37692, by norm_num⟩, p := 450809, hp := Block37632.hp450809, r := 80357, t := 371338, hrt := by decide, hc1 := Block37632.hc1450809, hpExp := Block37632.hpExp450809, ht := by decide },
  { original := ⟨37693, by norm_num⟩, p := 450811, hp := Block37632.hp450811, r := 359922, t := 405323, hrt := by decide, hc1 := Block37632.hc1450811, hpExp := Block37632.hpExp450811, ht := by decide },
  { original := ⟨37694, by norm_num⟩, p := 450811, hp := Block37632.hp450811, r := 375204, t := 233469, hrt := by decide, hc1 := Block37632.hc1450811, hpExp := Block37632.hpExp450811, ht := by decide },
  { original := ⟨37695, by norm_num⟩, p := 450811, hp := Block37632.hp450811, r := 396690, t := 262830, hrt := by decide, hc1 := Block37632.hc1450811, hpExp := Block37632.hpExp450811, ht := by decide },
  { original := ⟨37696, by norm_num⟩, p := 450817, hp := Block37632.hp450817, r := 145276, t := 421237, hrt := by decide, hc1 := Block37632.hc1450817, hpExp := Block37632.hpExp450817, ht := by decide },
  { original := ⟨37697, by norm_num⟩, p := 450829, hp := Block37632.hp450829, r := 337813, t := 150164, hrt := by decide, hc1 := Block37632.hc1450829, hpExp := Block37632.hpExp450829, ht := by decide },
  { original := ⟨37698, by norm_num⟩, p := 450839, hp := Block37632.hp450839, r := 44307, t := 395142, hrt := by decide, hc1 := Block37632.hc1450839, hpExp := Block37632.hpExp450839, ht := by decide },
  { original := ⟨37699, by norm_num⟩, p := 450839, hp := Block37632.hp450839, r := 131539, t := 190442, hrt := by decide, hc1 := Block37632.hc1450839, hpExp := Block37632.hpExp450839, ht := by decide },
  { original := ⟨37700, by norm_num⟩, p := 450839, hp := Block37632.hp450839, r := 364257, t := 316094, hrt := by decide, hc1 := Block37632.hc1450839, hpExp := Block37632.hpExp450839, ht := by decide },
  { original := ⟨37701, by norm_num⟩, p := 450847, hp := Block37632.hp450847, r := 265205, t := 213483, hrt := by decide, hc1 := Block37632.hc1450847, hpExp := Block37632.hpExp450847, ht := by decide },
  { original := ⟨37702, by norm_num⟩, p := 450881, hp := Block37632.hp450881, r := 297898, t := 90161, hrt := by decide, hc1 := Block37632.hc1450881, hpExp := Block37632.hpExp450881, ht := by decide },
  { original := ⟨37703, by norm_num⟩, p := 450887, hp := Block37632.hp450887, r := 431225, t := 390083, hrt := by decide, hc1 := Block37632.hc1450887, hpExp := Block37632.hpExp450887, ht := by decide },
  { original := ⟨37704, by norm_num⟩, p := 450893, hp := Block37632.hp450893, r := 434020, t := 436667, hrt := by decide, hc1 := Block37632.hc1450893, hpExp := Block37632.hpExp450893, ht := by decide },
  { original := ⟨37705, by norm_num⟩, p := 450913, hp := Block37632.hp450913, r := 367179, t := 303161, hrt := by decide, hc1 := Block37632.hc1450913, hpExp := Block37632.hpExp450913, ht := by decide },
  { original := ⟨37706, by norm_num⟩, p := 450917, hp := Block37632.hp450917, r := 165108, t := 414795, hrt := by decide, hc1 := Block37632.hc1450917, hpExp := Block37632.hpExp450917, ht := by decide },
  { original := ⟨37707, by norm_num⟩, p := 450943, hp := Block37632.hp450943, r := 402582, t := 366216, hrt := by decide, hc1 := Block37632.hc1450943, hpExp := Block37632.hpExp450943, ht := by decide },
  { original := ⟨37708, by norm_num⟩, p := 450949, hp := Block37632.hp450949, r := 23291, t := 366762, hrt := by decide, hc1 := Block37632.hc1450949, hpExp := Block37632.hpExp450949, ht := by decide },
  { original := ⟨37709, by norm_num⟩, p := 450949, hp := Block37632.hp450949, r := 95571, t := 385872, hrt := by decide, hc1 := Block37632.hc1450949, hpExp := Block37632.hpExp450949, ht := by decide },
  { original := ⟨37710, by norm_num⟩, p := 450949, hp := Block37632.hp450949, r := 289672, t := 149264, hrt := by decide, hc1 := Block37632.hc1450949, hpExp := Block37632.hpExp450949, ht := by decide },
  { original := ⟨37711, by norm_num⟩, p := 450971, hp := Block37632.hp450971, r := 97871, t := 47254, hrt := by decide, hc1 := Block37632.hc1450971, hpExp := Block37632.hpExp450971, ht := by decide },
  { original := ⟨37712, by norm_num⟩, p := 450971, hp := Block37632.hp450971, r := 258292, t := 6791, hrt := by decide, hc1 := Block37632.hc1450971, hpExp := Block37632.hpExp450971, ht := by decide },
  { original := ⟨37713, by norm_num⟩, p := 450971, hp := Block37632.hp450971, r := 322219, t := 396926, hrt := by decide, hc1 := Block37632.hc1450971, hpExp := Block37632.hpExp450971, ht := by decide },
  { original := ⟨37714, by norm_num⟩, p := 450991, hp := Block37632.hp450991, r := 351004, t := 240672, hrt := by decide, hc1 := Block37632.hc1450991, hpExp := Block37632.hpExp450991, ht := by decide },
  { original := ⟨37715, by norm_num⟩, p := 451039, hp := Block37632.hp451039, r := 300121, t := 286752, hrt := by decide, hc1 := Block37632.hc1451039, hpExp := Block37632.hpExp451039, ht := by decide },
  { original := ⟨37716, by norm_num⟩, p := 451039, hp := Block37632.hp451039, r := 419180, t := 326240, hrt := by decide, hc1 := Block37632.hc1451039, hpExp := Block37632.hpExp451039, ht := by decide },
  { original := ⟨37717, by norm_num⟩, p := 451039, hp := Block37632.hp451039, r := 433556, t := 289086, hrt := by decide, hc1 := Block37632.hc1451039, hpExp := Block37632.hpExp451039, ht := by decide },
  { original := ⟨37718, by norm_num⟩, p := 451051, hp := Block37632.hp451051, r := 352403, t := 76732, hrt := by decide, hc1 := Block37632.hc1451051, hpExp := Block37632.hpExp451051, ht := by decide },
  { original := ⟨37719, by norm_num⟩, p := 451057, hp := Block37632.hp451057, r := 219209, t := 241337, hrt := by decide, hc1 := Block37632.hc1451057, hpExp := Block37632.hpExp451057, ht := by decide },
  { original := ⟨37720, by norm_num⟩, p := 451069, hp := Block37632.hp451069, r := 425439, t := 269399, hrt := by decide, hc1 := Block37632.hc1451069, hpExp := Block37632.hpExp451069, ht := by decide },
  { original := ⟨37721, by norm_num⟩, p := 451093, hp := Block37632.hp451093, r := 50035, t := 184642, hrt := by decide, hc1 := Block37632.hc1451093, hpExp := Block37632.hpExp451093, ht := by decide },
  { original := ⟨37722, by norm_num⟩, p := 451093, hp := Block37632.hp451093, r := 157162, t := 101224, hrt := by decide, hc1 := Block37632.hc1451093, hpExp := Block37632.hpExp451093, ht := by decide },
  { original := ⟨37723, by norm_num⟩, p := 451093, hp := Block37632.hp451093, r := 158889, t := 165227, hrt := by decide, hc1 := Block37632.hc1451093, hpExp := Block37632.hpExp451093, ht := by decide },
  { original := ⟨37724, by norm_num⟩, p := 451097, hp := Block37632.hp451097, r := 100315, t := 187413, hrt := by decide, hc1 := Block37632.hc1451097, hpExp := Block37632.hpExp451097, ht := by decide },
  { original := ⟨37725, by norm_num⟩, p := 451097, hp := Block37632.hp451097, r := 137887, t := 13840, hrt := by decide, hc1 := Block37632.hc1451097, hpExp := Block37632.hpExp451097, ht := by decide },
  { original := ⟨37726, by norm_num⟩, p := 451097, hp := Block37632.hp451097, r := 355508, t := 249844, hrt := by decide, hc1 := Block37632.hc1451097, hpExp := Block37632.hpExp451097, ht := by decide },
  { original := ⟨37727, by norm_num⟩, p := 451103, hp := Block37632.hp451103, r := 264667, t := 388703, hrt := by decide, hc1 := Block37632.hc1451103, hpExp := Block37632.hpExp451103, ht := by decide },
  { original := ⟨37728, by norm_num⟩, p := 451177, hp := Block37632.hp451177, r := 7232, t := 315876, hrt := by decide, hc1 := Block37632.hc1451177, hpExp := Block37632.hpExp451177, ht := by decide },
  { original := ⟨37729, by norm_num⟩, p := 451177, hp := Block37632.hp451177, r := 46871, t := 389552, hrt := by decide, hc1 := Block37632.hc1451177, hpExp := Block37632.hpExp451177, ht := by decide },
  { original := ⟨37730, by norm_num⟩, p := 451177, hp := Block37632.hp451177, r := 307907, t := 196926, hrt := by decide, hc1 := Block37632.hc1451177, hpExp := Block37632.hpExp451177, ht := by decide },
  { original := ⟨37731, by norm_num⟩, p := 451181, hp := Block37632.hp451181, r := 156880, t := 109982, hrt := by decide, hc1 := Block37632.hc1451181, hpExp := Block37632.hpExp451181, ht := by decide },
  { original := ⟨37732, by norm_num⟩, p := 451181, hp := Block37632.hp451181, r := 310986, t := 208504, hrt := by decide, hc1 := Block37632.hc1451181, hpExp := Block37632.hpExp451181, ht := by decide },
  { original := ⟨37733, by norm_num⟩, p := 451181, hp := Block37632.hp451181, r := 429854, t := 132695, hrt := by decide, hc1 := Block37632.hc1451181, hpExp := Block37632.hpExp451181, ht := by decide },
  { original := ⟨37734, by norm_num⟩, p := 451183, hp := Block37632.hp451183, r := 31294, t := 327677, hrt := by decide, hc1 := Block37632.hc1451183, hpExp := Block37632.hpExp451183, ht := by decide },
  { original := ⟨37735, by norm_num⟩, p := 451201, hp := Block37632.hp451201, r := 102300, t := 368427, hrt := by decide, hc1 := Block37632.hc1451201, hpExp := Block37632.hpExp451201, ht := by decide },
  { original := ⟨37736, by norm_num⟩, p := 451279, hp := Block37632.hp451279, r := 103565, t := 160036, hrt := by decide, hc1 := Block37632.hc1451279, hpExp := Block37632.hpExp451279, ht := by decide },
  { original := ⟨37737, by norm_num⟩, p := 451301, hp := Block37632.hp451301, r := 134801, t := 286244, hrt := by decide, hc1 := Block37632.hc1451301, hpExp := Block37632.hpExp451301, ht := by decide },
  { original := ⟨37738, by norm_num⟩, p := 451303, hp := Block37632.hp451303, r := 311109, t := 401890, hrt := by decide, hc1 := Block37632.hc1451303, hpExp := Block37632.hpExp451303, ht := by decide },
  { original := ⟨37739, by norm_num⟩, p := 451309, hp := Block37632.hp451309, r := 44169, t := 363897, hrt := by decide, hc1 := Block37632.hc1451309, hpExp := Block37632.hpExp451309, ht := by decide },
  { original := ⟨37740, by norm_num⟩, p := 451313, hp := Block37632.hp451313, r := 77939, t := 358670, hrt := by decide, hc1 := Block37632.hc1451313, hpExp := Block37632.hpExp451313, ht := by decide },
  { original := ⟨37741, by norm_num⟩, p := 451337, hp := Block37632.hp451337, r := 327140, t := 108718, hrt := by decide, hc1 := Block37632.hc1451337, hpExp := Block37632.hpExp451337, ht := by decide },
  { original := ⟨37742, by norm_num⟩, p := 451343, hp := Block37632.hp451343, r := 227381, t := 147541, hrt := by decide, hc1 := Block37632.hc1451343, hpExp := Block37632.hpExp451343, ht := by decide },
  { original := ⟨37743, by norm_num⟩, p := 451387, hp := Block37632.hp451387, r := 181005, t := 405188, hrt := by decide, hc1 := Block37632.hc1451387, hpExp := Block37632.hpExp451387, ht := by decide },
  { original := ⟨37744, by norm_num⟩, p := 451441, hp := Block37632.hp451441, r := 437302, t := 302781, hrt := by decide, hc1 := Block37632.hc1451441, hpExp := Block37632.hpExp451441, ht := by decide },
  { original := ⟨37745, by norm_num⟩, p := 451499, hp := Block37632.hp451499, r := 137357, t := 248105, hrt := by decide, hc1 := Block37632.hc1451499, hpExp := Block37632.hpExp451499, ht := by decide },
  { original := ⟨37746, by norm_num⟩, p := 451519, hp := Block37632.hp451519, r := 98286, t := 140919, hrt := by decide, hc1 := Block37632.hc1451519, hpExp := Block37632.hpExp451519, ht := by decide },
  { original := ⟨37747, by norm_num⟩, p := 451541, hp := Block37632.hp451541, r := 257613, t := 279697, hrt := by decide, hc1 := Block37632.hc1451541, hpExp := Block37632.hpExp451541, ht := by decide },
  { original := ⟨37748, by norm_num⟩, p := 451547, hp := Block37632.hp451547, r := 276791, t := 158154, hrt := by decide, hc1 := Block37632.hc1451547, hpExp := Block37632.hpExp451547, ht := by decide },
  { original := ⟨37749, by norm_num⟩, p := 451609, hp := Block37632.hp451609, r := 200437, t := 268824, hrt := by decide, hc1 := Block37632.hc1451609, hpExp := Block37632.hpExp451609, ht := by decide },
  { original := ⟨37750, by norm_num⟩, p := 451657, hp := Block37632.hp451657, r := 343473, t := 303414, hrt := by decide, hc1 := Block37632.hc1451657, hpExp := Block37632.hpExp451657, ht := by decide },
  { original := ⟨37751, by norm_num⟩, p := 451669, hp := Block37632.hp451669, r := 364591, t := 40809, hrt := by decide, hc1 := Block37632.hc1451669, hpExp := Block37632.hpExp451669, ht := by decide },
  { original := ⟨37752, by norm_num⟩, p := 451691, hp := Block37632.hp451691, r := 141341, t := 242972, hrt := by decide, hc1 := Block37632.hc1451691, hpExp := Block37632.hpExp451691, ht := by decide },
  { original := ⟨37753, by norm_num⟩, p := 451709, hp := Block37632.hp451709, r := 29996, t := 100097, hrt := by decide, hc1 := Block37632.hc1451709, hpExp := Block37632.hpExp451709, ht := by decide },
  { original := ⟨37754, by norm_num⟩, p := 451709, hp := Block37632.hp451709, r := 336131, t := 197543, hrt := by decide, hc1 := Block37632.hc1451709, hpExp := Block37632.hpExp451709, ht := by decide },
  { original := ⟨37755, by norm_num⟩, p := 451709, hp := Block37632.hp451709, r := 354833, t := 154069, hrt := by decide, hc1 := Block37632.hc1451709, hpExp := Block37632.hpExp451709, ht := by decide },
  { original := ⟨37756, by norm_num⟩, p := 451723, hp := Block37632.hp451723, r := 123269, t := 182982, hrt := by decide, hc1 := Block37632.hc1451723, hpExp := Block37632.hpExp451723, ht := by decide },
  { original := ⟨37757, by norm_num⟩, p := 451747, hp := Block37632.hp451747, r := 5613, t := 312583, hrt := by decide, hc1 := Block37632.hc1451747, hpExp := Block37632.hpExp451747, ht := by decide },
  { original := ⟨37758, by norm_num⟩, p := 451753, hp := Block37632.hp451753, r := 162905, t := 351271, hrt := by decide, hc1 := Block37632.hc1451753, hpExp := Block37632.hpExp451753, ht := by decide },
  { original := ⟨37759, by norm_num⟩, p := 451753, hp := Block37632.hp451753, r := 203826, t := 285350, hrt := by decide, hc1 := Block37632.hc1451753, hpExp := Block37632.hpExp451753, ht := by decide },
  { original := ⟨37760, by norm_num⟩, p := 451753, hp := Block37632.hp451753, r := 356178, t := 266885, hrt := by decide, hc1 := Block37632.hc1451753, hpExp := Block37632.hpExp451753, ht := by decide },
  { original := ⟨37761, by norm_num⟩, p := 451771, hp := Block37632.hp451771, r := 155393, t := 241888, hrt := by decide, hc1 := Block37632.hc1451771, hpExp := Block37632.hpExp451771, ht := by decide },
  { original := ⟨37762, by norm_num⟩, p := 451771, hp := Block37632.hp451771, r := 301282, t := 1876, hrt := by decide, hc1 := Block37632.hc1451771, hpExp := Block37632.hpExp451771, ht := by decide },
  { original := ⟨37763, by norm_num⟩, p := 451771, hp := Block37632.hp451771, r := 344160, t := 208007, hrt := by decide, hc1 := Block37632.hc1451771, hpExp := Block37632.hpExp451771, ht := by decide },
  { original := ⟨37764, by norm_num⟩, p := 451783, hp := Block37632.hp451783, r := 229459, t := 12389, hrt := by decide, hc1 := Block37632.hc1451783, hpExp := Block37632.hpExp451783, ht := by decide },
  { original := ⟨37765, by norm_num⟩, p := 451783, hp := Block37632.hp451783, r := 261519, t := 4621, hrt := by decide, hc1 := Block37632.hc1451783, hpExp := Block37632.hpExp451783, ht := by decide },
  { original := ⟨37766, by norm_num⟩, p := 451783, hp := Block37632.hp451783, r := 384992, t := 434773, hrt := by decide, hc1 := Block37632.hc1451783, hpExp := Block37632.hpExp451783, ht := by decide },
  { original := ⟨37767, by norm_num⟩, p := 451793, hp := Block37632.hp451793, r := 197677, t := 61690, hrt := by decide, hc1 := Block37632.hc1451793, hpExp := Block37632.hpExp451793, ht := by decide },
  { original := ⟨37768, by norm_num⟩, p := 451793, hp := Block37632.hp451793, r := 315900, t := 341357, hrt := by decide, hc1 := Block37632.hc1451793, hpExp := Block37632.hpExp451793, ht := by decide },
  { original := ⟨37769, by norm_num⟩, p := 451793, hp := Block37632.hp451793, r := 343665, t := 48746, hrt := by decide, hc1 := Block37632.hc1451793, hpExp := Block37632.hpExp451793, ht := by decide },
  { original := ⟨37770, by norm_num⟩, p := 451799, hp := Block37632.hp451799, r := 164633, t := 407843, hrt := by decide, hc1 := Block37632.hc1451799, hpExp := Block37632.hpExp451799, ht := by decide },
  { original := ⟨37771, by norm_num⟩, p := 451823, hp := Block37632.hp451823, r := 87943, t := 293282, hrt := by decide, hc1 := Block37632.hc1451823, hpExp := Block37632.hpExp451823, ht := by decide },
  { original := ⟨37772, by norm_num⟩, p := 451831, hp := Block37632.hp451831, r := 43727, t := 379457, hrt := by decide, hc1 := Block37632.hc1451831, hpExp := Block37632.hpExp451831, ht := by decide },
  { original := ⟨37773, by norm_num⟩, p := 451837, hp := Block37632.hp451837, r := 142277, t := 317165, hrt := by decide, hc1 := Block37632.hc1451837, hpExp := Block37632.hpExp451837, ht := by decide },
  { original := ⟨37774, by norm_num⟩, p := 451859, hp := Block37632.hp451859, r := 276263, t := 331086, hrt := by decide, hc1 := Block37632.hc1451859, hpExp := Block37632.hpExp451859, ht := by decide },
  { original := ⟨37775, by norm_num⟩, p := 451901, hp := Block37632.hp451901, r := 429075, t := 5816, hrt := by decide, hc1 := Block37632.hc1451901, hpExp := Block37632.hpExp451901, ht := by decide },
  { original := ⟨37776, by norm_num⟩, p := 451903, hp := Block37632.hp451903, r := 191372, t := 375571, hrt := by decide, hc1 := Block37632.hc1451903, hpExp := Block37632.hpExp451903, ht := by decide },
  { original := ⟨37777, by norm_num⟩, p := 451903, hp := Block37632.hp451903, r := 199573, t := 236221, hrt := by decide, hc1 := Block37632.hc1451903, hpExp := Block37632.hpExp451903, ht := by decide },
  { original := ⟨37778, by norm_num⟩, p := 451903, hp := Block37632.hp451903, r := 249412, t := 292014, hrt := by decide, hc1 := Block37632.hc1451903, hpExp := Block37632.hpExp451903, ht := by decide },
  { original := ⟨37779, by norm_num⟩, p := 451909, hp := Block37632.hp451909, r := 67514, t := 390870, hrt := by decide, hc1 := Block37632.hc1451909, hpExp := Block37632.hpExp451909, ht := by decide },
  { original := ⟨37780, by norm_num⟩, p := 451921, hp := Block37632.hp451921, r := 298641, t := 404655, hrt := by decide, hc1 := Block37632.hc1451921, hpExp := Block37632.hpExp451921, ht := by decide },
  { original := ⟨37781, by norm_num⟩, p := 451933, hp := Block37632.hp451933, r := 83002, t := 245574, hrt := by decide, hc1 := Block37632.hc1451933, hpExp := Block37632.hpExp451933, ht := by decide },
  { original := ⟨37782, by norm_num⟩, p := 451933, hp := Block37632.hp451933, r := 284006, t := 360895, hrt := by decide, hc1 := Block37632.hc1451933, hpExp := Block37632.hpExp451933, ht := by decide },
  { original := ⟨37783, by norm_num⟩, p := 451933, hp := Block37632.hp451933, r := 337712, t := 297397, hrt := by decide, hc1 := Block37632.hc1451933, hpExp := Block37632.hpExp451933, ht := by decide },
  { original := ⟨37784, by norm_num⟩, p := 451937, hp := Block37632.hp451937, r := 14395, t := 261367, hrt := by decide, hc1 := Block37632.hc1451937, hpExp := Block37632.hpExp451937, ht := by decide },
  { original := ⟨37785, by norm_num⟩, p := 451961, hp := Block37632.hp451961, r := 84542, t := 444849, hrt := by decide, hc1 := Block37632.hc1451961, hpExp := Block37632.hpExp451961, ht := by decide },
  { original := ⟨37786, by norm_num⟩, p := 451961, hp := Block37632.hp451961, r := 393665, t := 449471, hrt := by decide, hc1 := Block37632.hc1451961, hpExp := Block37632.hpExp451961, ht := by decide },
  { original := ⟨37787, by norm_num⟩, p := 451961, hp := Block37632.hp451961, r := 402704, t := 9602, hrt := by decide, hc1 := Block37632.hc1451961, hpExp := Block37632.hpExp451961, ht := by decide },
  { original := ⟨37788, by norm_num⟩, p := 451967, hp := Block37632.hp451967, r := 52049, t := 25454, hrt := by decide, hc1 := Block37632.hc1451967, hpExp := Block37632.hpExp451967, ht := by decide },
  { original := ⟨37789, by norm_num⟩, p := 451967, hp := Block37632.hp451967, r := 100681, t := 304971, hrt := by decide, hc1 := Block37632.hc1451967, hpExp := Block37632.hpExp451967, ht := by decide },
  { original := ⟨37790, by norm_num⟩, p := 451967, hp := Block37632.hp451967, r := 231601, t := 121542, hrt := by decide, hc1 := Block37632.hc1451967, hpExp := Block37632.hpExp451967, ht := by decide },
  { original := ⟨37791, by norm_num⟩, p := 451987, hp := Block37632.hp451987, r := 22210, t := 96706, hrt := by decide, hc1 := Block37632.hc1451987, hpExp := Block37632.hpExp451987, ht := by decide },
  { original := ⟨37792, by norm_num⟩, p := 451987, hp := Block37632.hp451987, r := 116394, t := 27530, hrt := by decide, hc1 := Block37632.hc1451987, hpExp := Block37632.hpExp451987, ht := by decide },
  { original := ⟨37793, by norm_num⟩, p := 451987, hp := Block37632.hp451987, r := 136418, t := 327751, hrt := by decide, hc1 := Block37632.hc1451987, hpExp := Block37632.hpExp451987, ht := by decide },
  { original := ⟨37794, by norm_num⟩, p := 452009, hp := Block37632.hp452009, r := 431664, t := 183699, hrt := by decide, hc1 := Block37632.hc1452009, hpExp := Block37632.hpExp452009, ht := by decide },
  { original := ⟨37795, by norm_num⟩, p := 452033, hp := Block37632.hp452033, r := 217315, t := 285599, hrt := by decide, hc1 := Block37632.hc1452033, hpExp := Block37632.hpExp452033, ht := by decide },
  { original := ⟨37796, by norm_num⟩, p := 452033, hp := Block37632.hp452033, r := 238719, t := 366753, hrt := by decide, hc1 := Block37632.hc1452033, hpExp := Block37632.hpExp452033, ht := by decide },
  { original := ⟨37797, by norm_num⟩, p := 452033, hp := Block37632.hp452033, r := 287640, t := 251714, hrt := by decide, hc1 := Block37632.hc1452033, hpExp := Block37632.hpExp452033, ht := by decide },
  { original := ⟨37798, by norm_num⟩, p := 452041, hp := Block37632.hp452041, r := 249939, t := 388147, hrt := by decide, hc1 := Block37632.hc1452041, hpExp := Block37632.hpExp452041, ht := by decide },
  { original := ⟨37799, by norm_num⟩, p := 452041, hp := Block37632.hp452041, r := 273411, t := 442094, hrt := by decide, hc1 := Block37632.hc1452041, hpExp := Block37632.hpExp452041, ht := by decide },
  { original := ⟨37800, by norm_num⟩, p := 452041, hp := Block37632.hp452041, r := 301194, t := 73841, hrt := by decide, hc1 := Block37632.hc1452041, hpExp := Block37632.hpExp452041, ht := by decide },
  { original := ⟨37801, by norm_num⟩, p := 452077, hp := Block37632.hp452077, r := 423709, t := 174587, hrt := by decide, hc1 := Block37632.hc1452077, hpExp := Block37632.hpExp452077, ht := by decide },
  { original := ⟨37802, by norm_num⟩, p := 452083, hp := Block37632.hp452083, r := 249938, t := 330273, hrt := by decide, hc1 := Block37632.hc1452083, hpExp := Block37632.hpExp452083, ht := by decide },
  { original := ⟨37803, by norm_num⟩, p := 452087, hp := Block37632.hp452087, r := 240274, t := 115678, hrt := by decide, hc1 := Block37632.hc1452087, hpExp := Block37632.hpExp452087, ht := by decide },
  { original := ⟨37804, by norm_num⟩, p := 452131, hp := Block37632.hp452131, r := 110626, t := 397887, hrt := by decide, hc1 := Block37632.hc1452131, hpExp := Block37632.hpExp452131, ht := by decide },
  { original := ⟨37805, by norm_num⟩, p := 452159, hp := Block37632.hp452159, r := 121521, t := 114390, hrt := by decide, hc1 := Block37632.hc1452159, hpExp := Block37632.hpExp452159, ht := by decide },
  { original := ⟨37806, by norm_num⟩, p := 452171, hp := Block37632.hp452171, r := 211398, t := 253513, hrt := by decide, hc1 := Block37632.hc1452171, hpExp := Block37632.hpExp452171, ht := by decide },
  { original := ⟨37807, by norm_num⟩, p := 452191, hp := Block37632.hp452191, r := 207960, t := 115613, hrt := by decide, hc1 := Block37632.hc1452191, hpExp := Block37632.hpExp452191, ht := by decide },
  { original := ⟨37808, by norm_num⟩, p := 452213, hp := Block37632.hp452213, r := 357696, t := 243765, hrt := by decide, hc1 := Block37632.hc1452213, hpExp := Block37632.hpExp452213, ht := by decide },
  { original := ⟨37809, by norm_num⟩, p := 452233, hp := Block37632.hp452233, r := 21570, t := 39705, hrt := by decide, hc1 := Block37632.hc1452233, hpExp := Block37632.hpExp452233, ht := by decide },
  { original := ⟨37810, by norm_num⟩, p := 452239, hp := Block37632.hp452239, r := 230923, t := 187133, hrt := by decide, hc1 := Block37632.hc1452239, hpExp := Block37632.hpExp452239, ht := by decide },
  { original := ⟨37811, by norm_num⟩, p := 452269, hp := Block37632.hp452269, r := 360057, t := 304143, hrt := by decide, hc1 := Block37632.hc1452269, hpExp := Block37632.hpExp452269, ht := by decide },
  { original := ⟨37812, by norm_num⟩, p := 452279, hp := Block37632.hp452279, r := 396081, t := 293713, hrt := by decide, hc1 := Block37632.hc1452279, hpExp := Block37632.hpExp452279, ht := by decide },
  { original := ⟨37813, by norm_num⟩, p := 452293, hp := Block37632.hp452293, r := 157843, t := 144103, hrt := by decide, hc1 := Block37632.hc1452293, hpExp := Block37632.hpExp452293, ht := by decide },
  { original := ⟨37814, by norm_num⟩, p := 452297, hp := Block37632.hp452297, r := 264008, t := 258406, hrt := by decide, hc1 := Block37632.hc1452297, hpExp := Block37632.hpExp452297, ht := by decide },
  { original := ⟨37815, by norm_num⟩, p := 452297, hp := Block37632.hp452297, r := 275285, t := 326197, hrt := by decide, hc1 := Block37632.hc1452297, hpExp := Block37632.hpExp452297, ht := by decide },
  { original := ⟨37816, by norm_num⟩, p := 452297, hp := Block37632.hp452297, r := 278516, t := 319991, hrt := by decide, hc1 := Block37632.hc1452297, hpExp := Block37632.hpExp452297, ht := by decide },
  { original := ⟨37817, by norm_num⟩, p := 452329, hp := Block37632.hp452329, r := 179679, t := 16573, hrt := by decide, hc1 := Block37632.hc1452329, hpExp := Block37632.hpExp452329, ht := by decide },
  { original := ⟨37818, by norm_num⟩, p := 452329, hp := Block37632.hp452329, r := 234242, t := 193620, hrt := by decide, hc1 := Block37632.hc1452329, hpExp := Block37632.hpExp452329, ht := by decide },
  { original := ⟨37819, by norm_num⟩, p := 452329, hp := Block37632.hp452329, r := 398852, t := 242136, hrt := by decide, hc1 := Block37632.hc1452329, hpExp := Block37632.hpExp452329, ht := by decide },
  { original := ⟨37820, by norm_num⟩, p := 452363, hp := Block37632.hp452363, r := 416823, t := 10549, hrt := by decide, hc1 := Block37632.hc1452363, hpExp := Block37632.hpExp452363, ht := by decide },
  { original := ⟨37821, by norm_num⟩, p := 452393, hp := Block37632.hp452393, r := 105129, t := 389616, hrt := by decide, hc1 := Block37632.hc1452393, hpExp := Block37632.hpExp452393, ht := by decide },
  { original := ⟨37822, by norm_num⟩, p := 452497, hp := Block37632.hp452497, r := 86350, t := 397304, hrt := by decide, hc1 := Block37632.hc1452497, hpExp := Block37632.hpExp452497, ht := by decide },
  { original := ⟨37823, by norm_num⟩, p := 452519, hp := Block37632.hp452519, r := 178685, t := 153498, hrt := by decide, hc1 := Block37632.hc1452519, hpExp := Block37632.hpExp452519, ht := by decide },
  { original := ⟨37824, by norm_num⟩, p := 452531, hp := Block37632.hp452531, r := 53389, t := 439921, hrt := by decide, hc1 := Block37632.hc1452531, hpExp := Block37632.hpExp452531, ht := by decide },
  { original := ⟨37825, by norm_num⟩, p := 452537, hp := Block37632.hp452537, r := 428738, t := 323277, hrt := by decide, hc1 := Block37632.hc1452537, hpExp := Block37632.hpExp452537, ht := by decide },
  { original := ⟨37826, by norm_num⟩, p := 452579, hp := Block37632.hp452579, r := 33440, t := 96900, hrt := by decide, hc1 := Block37632.hc1452579, hpExp := Block37632.hpExp452579, ht := by decide },
  { original := ⟨37827, by norm_num⟩, p := 452579, hp := Block37632.hp452579, r := 106120, t := 147928, hrt := by decide, hc1 := Block37632.hc1452579, hpExp := Block37632.hpExp452579, ht := by decide },
  { original := ⟨37828, by norm_num⟩, p := 452579, hp := Block37632.hp452579, r := 377829, t := 207751, hrt := by decide, hc1 := Block37632.hc1452579, hpExp := Block37632.hpExp452579, ht := by decide },
  { original := ⟨37829, by norm_num⟩, p := 452587, hp := Block37632.hp452587, r := 80207, t := 156961, hrt := by decide, hc1 := Block37632.hc1452587, hpExp := Block37632.hpExp452587, ht := by decide },
  { original := ⟨37830, by norm_num⟩, p := 452597, hp := Block37632.hp452597, r := 99168, t := 194071, hrt := by decide, hc1 := Block37632.hc1452597, hpExp := Block37632.hpExp452597, ht := by decide },
  { original := ⟨37831, by norm_num⟩, p := 452597, hp := Block37632.hp452597, r := 237396, t := 332415, hrt := by decide, hc1 := Block37632.hc1452597, hpExp := Block37632.hpExp452597, ht := by decide },
  { original := ⟨37832, by norm_num⟩, p := 452597, hp := Block37632.hp452597, r := 417168, t := 378708, hrt := by decide, hc1 := Block37632.hc1452597, hpExp := Block37632.hpExp452597, ht := by decide },
  { original := ⟨37833, by norm_num⟩, p := 452611, hp := Block37632.hp452611, r := 416913, t := 377039, hrt := by decide, hc1 := Block37632.hc1452611, hpExp := Block37632.hpExp452611, ht := by decide },
  { original := ⟨37834, by norm_num⟩, p := 452671, hp := Block37632.hp452671, r := 145043, t := 94792, hrt := by decide, hc1 := Block37632.hc1452671, hpExp := Block37632.hpExp452671, ht := by decide },
  { original := ⟨37835, by norm_num⟩, p := 452687, hp := Block37632.hp452687, r := 81117, t := 344296, hrt := by decide, hc1 := Block37632.hc1452687, hpExp := Block37632.hpExp452687, ht := by decide },
  { original := ⟨37836, by norm_num⟩, p := 452687, hp := Block37632.hp452687, r := 196309, t := 185801, hrt := by decide, hc1 := Block37632.hc1452687, hpExp := Block37632.hpExp452687, ht := by decide },
  { original := ⟨37837, by norm_num⟩, p := 452687, hp := Block37632.hp452687, r := 227488, t := 375277, hrt := by decide, hc1 := Block37632.hc1452687, hpExp := Block37632.hpExp452687, ht := by decide },
  { original := ⟨37838, by norm_num⟩, p := 452689, hp := Block37632.hp452689, r := 88232, t := 356271, hrt := by decide, hc1 := Block37632.hc1452689, hpExp := Block37632.hpExp452689, ht := by decide },
  { original := ⟨37839, by norm_num⟩, p := 452689, hp := Block37632.hp452689, r := 167958, t := 123099, hrt := by decide, hc1 := Block37632.hc1452689, hpExp := Block37632.hpExp452689, ht := by decide },
  { original := ⟨37840, by norm_num⟩, p := 452689, hp := Block37632.hp452689, r := 313742, t := 426008, hrt := by decide, hc1 := Block37632.hc1452689, hpExp := Block37632.hpExp452689, ht := by decide },
  { original := ⟨37841, by norm_num⟩, p := 452701, hp := Block37632.hp452701, r := 184030, t := 39009, hrt := by decide, hc1 := Block37632.hc1452701, hpExp := Block37632.hpExp452701, ht := by decide },
  { original := ⟨37842, by norm_num⟩, p := 452731, hp := Block37632.hp452731, r := 120495, t := 306969, hrt := by decide, hc1 := Block37632.hc1452731, hpExp := Block37632.hpExp452731, ht := by decide },
  { original := ⟨37843, by norm_num⟩, p := 452731, hp := Block37632.hp452731, r := 319238, t := 38760, hrt := by decide, hc1 := Block37632.hc1452731, hpExp := Block37632.hpExp452731, ht := by decide },
  { original := ⟨37844, by norm_num⟩, p := 452731, hp := Block37632.hp452731, r := 367836, t := 107002, hrt := by decide, hc1 := Block37632.hc1452731, hpExp := Block37632.hpExp452731, ht := by decide },
  { original := ⟨37845, by norm_num⟩, p := 452773, hp := Block37632.hp452773, r := 232068, t := 50713, hrt := by decide, hc1 := Block37632.hc1452773, hpExp := Block37632.hpExp452773, ht := by decide },
  { original := ⟨37846, by norm_num⟩, p := 452797, hp := Block37632.hp452797, r := 144614, t := 220653, hrt := by decide, hc1 := Block37632.hc1452797, hpExp := Block37632.hpExp452797, ht := by decide },
  { original := ⟨37847, by norm_num⟩, p := 452831, hp := Block37632.hp452831, r := 220580, t := 64785, hrt := by decide, hc1 := Block37632.hc1452831, hpExp := Block37632.hpExp452831, ht := by decide },
  { original := ⟨37848, by norm_num⟩, p := 452857, hp := Block37632.hp452857, r := 236126, t := 334547, hrt := by decide, hc1 := Block37632.hc1452857, hpExp := Block37632.hpExp452857, ht := by decide },
  { original := ⟨37849, by norm_num⟩, p := 452873, hp := Block37632.hp452873, r := 14786, t := 84141, hrt := by decide, hc1 := Block37632.hc1452873, hpExp := Block37632.hpExp452873, ht := by decide },
  { original := ⟨37850, by norm_num⟩, p := 452873, hp := Block37632.hp452873, r := 306832, t := 11101, hrt := by decide, hc1 := Block37632.hc1452873, hpExp := Block37632.hpExp452873, ht := by decide },
  { original := ⟨37851, by norm_num⟩, p := 452873, hp := Block37632.hp452873, r := 409211, t := 357631, hrt := by decide, hc1 := Block37632.hc1452873, hpExp := Block37632.hpExp452873, ht := by decide },
  { original := ⟨37852, by norm_num⟩, p := 452923, hp := Block37632.hp452923, r := 416505, t := 254576, hrt := by decide, hc1 := Block37632.hc1452923, hpExp := Block37632.hpExp452923, ht := by decide },
  { original := ⟨37853, by norm_num⟩, p := 452983, hp := Block37632.hp452983, r := 395508, t := 332803, hrt := by decide, hc1 := Block37632.hc1452983, hpExp := Block37632.hpExp452983, ht := by decide },
  { original := ⟨37854, by norm_num⟩, p := 452989, hp := Block37632.hp452989, r := 169015, t := 349505, hrt := by decide, hc1 := Block37632.hc1452989, hpExp := Block37632.hpExp452989, ht := by decide },
  { original := ⟨37855, by norm_num⟩, p := 453023, hp := Block37632.hp453023, r := 355293, t := 277217, hrt := by decide, hc1 := Block37632.hc1453023, hpExp := Block37632.hpExp453023, ht := by decide },
  { original := ⟨37856, by norm_num⟩, p := 453029, hp := Block37632.hp453029, r := 450312, t := 287678, hrt := by decide, hc1 := Block37632.hc1453029, hpExp := Block37632.hpExp453029, ht := by decide },
  { original := ⟨37857, by norm_num⟩, p := 453053, hp := Block37632.hp453053, r := 299466, t := 98724, hrt := by decide, hc1 := Block37632.hc1453053, hpExp := Block37632.hpExp453053, ht := by decide },
  { original := ⟨37858, by norm_num⟩, p := 453073, hp := Block37632.hp453073, r := 150616, t := 169210, hrt := by decide, hc1 := Block37632.hc1453073, hpExp := Block37632.hpExp453073, ht := by decide },
  { original := ⟨37859, by norm_num⟩, p := 453107, hp := Block37632.hp453107, r := 15473, t := 419829, hrt := by decide, hc1 := Block37632.hc1453107, hpExp := Block37632.hpExp453107, ht := by decide },
  { original := ⟨37860, by norm_num⟩, p := 453119, hp := Block37632.hp453119, r := 132437, t := 312567, hrt := by decide, hc1 := Block37632.hc1453119, hpExp := Block37632.hpExp453119, ht := by decide },
  { original := ⟨37861, by norm_num⟩, p := 453119, hp := Block37632.hp453119, r := 132826, t := 323228, hrt := by decide, hc1 := Block37632.hc1453119, hpExp := Block37632.hpExp453119, ht := by decide },
  { original := ⟨37862, by norm_num⟩, p := 453119, hp := Block37632.hp453119, r := 327984, t := 270443, hrt := by decide, hc1 := Block37632.hc1453119, hpExp := Block37632.hpExp453119, ht := by decide },
  { original := ⟨37863, by norm_num⟩, p := 453133, hp := Block37632.hp453133, r := 148737, t := 128678, hrt := by decide, hc1 := Block37632.hc1453133, hpExp := Block37632.hpExp453133, ht := by decide },
  { original := ⟨37864, by norm_num⟩, p := 453137, hp := Block37632.hp453137, r := 369439, t := 117405, hrt := by decide, hc1 := Block37632.hc1453137, hpExp := Block37632.hpExp453137, ht := by decide },
  { original := ⟨37865, by norm_num⟩, p := 453143, hp := Block37632.hp453143, r := 206983, t := 436683, hrt := by decide, hc1 := Block37632.hc1453143, hpExp := Block37632.hpExp453143, ht := by decide },
  { original := ⟨37866, by norm_num⟩, p := 453143, hp := Block37632.hp453143, r := 348056, t := 182151, hrt := by decide, hc1 := Block37632.hc1453143, hpExp := Block37632.hpExp453143, ht := by decide },
  { original := ⟨37867, by norm_num⟩, p := 453143, hp := Block37632.hp453143, r := 355342, t := 287452, hrt := by decide, hc1 := Block37632.hc1453143, hpExp := Block37632.hpExp453143, ht := by decide },
  { original := ⟨37868, by norm_num⟩, p := 453157, hp := Block37632.hp453157, r := 266844, t := 161134, hrt := by decide, hc1 := Block37632.hc1453157, hpExp := Block37632.hpExp453157, ht := by decide },
  { original := ⟨37869, by norm_num⟩, p := 453157, hp := Block37632.hp453157, r := 385983, t := 182690, hrt := by decide, hc1 := Block37632.hc1453157, hpExp := Block37632.hpExp453157, ht := by decide },
  { original := ⟨37870, by norm_num⟩, p := 453157, hp := Block37632.hp453157, r := 424933, t := 109333, hrt := by decide, hc1 := Block37632.hc1453157, hpExp := Block37632.hpExp453157, ht := by decide },
  { original := ⟨37871, by norm_num⟩, p := 453161, hp := Block37632.hp453161, r := 440911, t := 376271, hrt := by decide, hc1 := Block37632.hc1453161, hpExp := Block37632.hpExp453161, ht := by decide },
  { original := ⟨37872, by norm_num⟩, p := 453197, hp := Block37632.hp453197, r := 435994, t := 278852, hrt := by decide, hc1 := Block37632.hc1453197, hpExp := Block37632.hpExp453197, ht := by decide },
  { original := ⟨37873, by norm_num⟩, p := 453199, hp := Block37632.hp453199, r := 50535, t := 19846, hrt := by decide, hc1 := Block37632.hc1453199, hpExp := Block37632.hpExp453199, ht := by decide },
  { original := ⟨37874, by norm_num⟩, p := 453199, hp := Block37632.hp453199, r := 163133, t := 440686, hrt := by decide, hc1 := Block37632.hc1453199, hpExp := Block37632.hpExp453199, ht := by decide },
  { original := ⟨37875, by norm_num⟩, p := 453199, hp := Block37632.hp453199, r := 261913, t := 445866, hrt := by decide, hc1 := Block37632.hc1453199, hpExp := Block37632.hpExp453199, ht := by decide },
  { original := ⟨37876, by norm_num⟩, p := 453209, hp := Block37632.hp453209, r := 42163, t := 416310, hrt := by decide, hc1 := Block37632.hc1453209, hpExp := Block37632.hpExp453209, ht := by decide },
  { original := ⟨37877, by norm_num⟩, p := 453217, hp := Block37632.hp453217, r := 30750, t := 180896, hrt := by decide, hc1 := Block37632.hc1453217, hpExp := Block37632.hpExp453217, ht := by decide },
  { original := ⟨37878, by norm_num⟩, p := 453227, hp := Block37632.hp453227, r := 79567, t := 335871, hrt := by decide, hc1 := Block37632.hc1453227, hpExp := Block37632.hpExp453227, ht := by decide },
  { original := ⟨37879, by norm_num⟩, p := 453239, hp := Block37632.hp453239, r := 284998, t := 89359, hrt := by decide, hc1 := Block37632.hc1453239, hpExp := Block37632.hpExp453239, ht := by decide },
  { original := ⟨37880, by norm_num⟩, p := 453239, hp := Block37632.hp453239, r := 314730, t := 421629, hrt := by decide, hc1 := Block37632.hc1453239, hpExp := Block37632.hpExp453239, ht := by decide },
  { original := ⟨37881, by norm_num⟩, p := 453239, hp := Block37632.hp453239, r := 328899, t := 395490, hrt := by decide, hc1 := Block37632.hc1453239, hpExp := Block37632.hpExp453239, ht := by decide },
  { original := ⟨37882, by norm_num⟩, p := 453247, hp := Block37632.hp453247, r := 366214, t := 4734, hrt := by decide, hc1 := Block37632.hc1453247, hpExp := Block37632.hpExp453247, ht := by decide },
  { original := ⟨37883, by norm_num⟩, p := 453301, hp := Block37632.hp453301, r := 121072, t := 124013, hrt := by decide, hc1 := Block37632.hc1453301, hpExp := Block37632.hpExp453301, ht := by decide },
  { original := ⟨37884, by norm_num⟩, p := 453311, hp := Block37632.hp453311, r := 204479, t := 163280, hrt := by decide, hc1 := Block37632.hc1453311, hpExp := Block37632.hpExp453311, ht := by decide },
  { original := ⟨37885, by norm_num⟩, p := 453311, hp := Block37632.hp453311, r := 228469, t := 231978, hrt := by decide, hc1 := Block37632.hc1453311, hpExp := Block37632.hpExp453311, ht := by decide },
  { original := ⟨37886, by norm_num⟩, p := 453311, hp := Block37632.hp453311, r := 318788, t := 58053, hrt := by decide, hc1 := Block37632.hc1453311, hpExp := Block37632.hpExp453311, ht := by decide },
  { original := ⟨37887, by norm_num⟩, p := 453329, hp := Block37632.hp453329, r := 79086, t := 368, hrt := by decide, hc1 := Block37632.hc1453329, hpExp := Block37632.hpExp453329, ht := by decide },
  { original := ⟨37888, by norm_num⟩, p := 453329, hp := Block37632.hp453329, r := 145197, t := 23619, hrt := by decide, hc1 := Block37632.hc1453329, hpExp := Block37632.hpExp453329, ht := by decide },
  { original := ⟨37889, by norm_num⟩, p := 453329, hp := Block37632.hp453329, r := 230817, t := 429342, hrt := by decide, hc1 := Block37632.hc1453329, hpExp := Block37632.hpExp453329, ht := by decide },
  { original := ⟨37890, by norm_num⟩, p := 453347, hp := Block37632.hp453347, r := 272942, t := 246635, hrt := by decide, hc1 := Block37632.hc1453347, hpExp := Block37632.hpExp453347, ht := by decide },
  { original := ⟨37891, by norm_num⟩, p := 453371, hp := Block37632.hp453371, r := 57222, t := 230135, hrt := by decide, hc1 := Block37632.hc1453371, hpExp := Block37632.hpExp453371, ht := by decide },
  { original := ⟨37892, by norm_num⟩, p := 453377, hp := Block37632.hp453377, r := 370547, t := 238106, hrt := by decide, hc1 := Block37632.hc1453377, hpExp := Block37632.hpExp453377, ht := by decide },
  { original := ⟨37893, by norm_num⟩, p := 453451, hp := Block37632.hp453451, r := 411634, t := 40028, hrt := by decide, hc1 := Block37632.hc1453451, hpExp := Block37632.hpExp453451, ht := by decide },
  { original := ⟨37894, by norm_num⟩, p := 453461, hp := Block37632.hp453461, r := 145753, t := 70512, hrt := by decide, hc1 := Block37632.hc1453461, hpExp := Block37632.hpExp453461, ht := by decide },
  { original := ⟨37895, by norm_num⟩, p := 453527, hp := Block37632.hp453527, r := 140026, t := 397835, hrt := by decide, hc1 := Block37632.hc1453527, hpExp := Block37632.hpExp453527, ht := by decide },
  { original := ⟨37896, by norm_num⟩, p := 453527, hp := Block37632.hp453527, r := 336470, t := 161489, hrt := by decide, hc1 := Block37632.hc1453527, hpExp := Block37632.hpExp453527, ht := by decide },
  { original := ⟨37897, by norm_num⟩, p := 453527, hp := Block37632.hp453527, r := 384140, t := 347730, hrt := by decide, hc1 := Block37632.hc1453527, hpExp := Block37632.hpExp453527, ht := by decide },
  { original := ⟨37898, by norm_num⟩, p := 453553, hp := Block37632.hp453553, r := 111884, t := 38006, hrt := by decide, hc1 := Block37632.hc1453553, hpExp := Block37632.hpExp453553, ht := by decide },
  { original := ⟨37899, by norm_num⟩, p := 453553, hp := Block37632.hp453553, r := 191769, t := 143193, hrt := by decide, hc1 := Block37632.hc1453553, hpExp := Block37632.hpExp453553, ht := by decide },
  { original := ⟨37900, by norm_num⟩, p := 453553, hp := Block37632.hp453553, r := 294393, t := 272354, hrt := by decide, hc1 := Block37632.hc1453553, hpExp := Block37632.hpExp453553, ht := by decide },
  { original := ⟨37901, by norm_num⟩, p := 453569, hp := Block37632.hp453569, r := 308188, t := 354169, hrt := by decide, hc1 := Block37632.hc1453569, hpExp := Block37632.hpExp453569, ht := by decide },
  { original := ⟨37902, by norm_num⟩, p := 453599, hp := Block37632.hp453599, r := 306031, t := 260257, hrt := by decide, hc1 := Block37632.hc1453599, hpExp := Block37632.hpExp453599, ht := by decide },
  { original := ⟨37903, by norm_num⟩, p := 453601, hp := Block37632.hp453601, r := 32322, t := 168610, hrt := by decide, hc1 := Block37632.hc1453601, hpExp := Block37632.hpExp453601, ht := by decide },
  { original := ⟨37904, by norm_num⟩, p := 453617, hp := Block37632.hp453617, r := 283183, t := 352485, hrt := by decide, hc1 := Block37632.hc1453617, hpExp := Block37632.hpExp453617, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime37632 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert37632 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert37632_original : CertSeq 37632 cert37632 := by intro i; fin_cases i <;> rfl

theorem cert37632_rawRoot (i : Fin 256) : rawEval (cert37632 i).p (cert37632 i).r = 0 := by
  exact cert_rawRoot (cert37632 i)

@[simp] theorem prime37632_absNorm (i : Fin 256) :
    (prime37632 i).asIdeal.absNorm = (cert37632 i).p := by
  simp [prime37632]

@[simp] theorem prime37632_inertiaDeg (i : Fin 256) :
    (prime37632 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime37632]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert37632_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert37632_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime37632_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime37632_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot

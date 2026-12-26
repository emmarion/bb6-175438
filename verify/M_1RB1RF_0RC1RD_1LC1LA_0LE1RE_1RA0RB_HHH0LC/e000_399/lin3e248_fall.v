From BusyCoq Require Individual62 TM.
From L3 Require lin3e202_blank lin3e202_five lin3e221_start lin3e227_relay lin3e229_test lin3e230_fire lin3e236_deposit lin3e236_push lin3e236_turns lin3e237_affine lin3e237_amount lin3e238_cross lin3e238_guard lin3e241_size lin3e242_down lin3e242_supply lin3e248_contact lin3e93_sweep.
From L3 Require Import lin3e248_contact lin3e202_five lin3e241_size lin3e242_supply lin3e242_down.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e230_fire lin3e236_turns lin3e236_deposit lin3e236_push lin3e229_test.
Import ListNotations.
From L3 Require Import lin3e237_amount lin3e237_affine lin3e238_guard lin3e238_cross lin3e221_start lin3e202_blank lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 lin3e228_loop.Loop lin3e228_free.Aligned balanceAt passesU third.
Local Opaque lin3e234_scale.even3 lin3e235_resume.keep3 depositSize lin3e236_back.issued triple lin3e236_back.stored3 after3 lin3e236_fresh.freshL.
Local Opaque ready4 lin3e228_two.twoTurns lin3e229_facts.fits lin3e229_facts.highLast lin3e227_first.placedL.
Local Opaque lin3e238_merge.at4 allows3 budget3 synced balance3 even4.
Local Opaque lin3e239_point.stopped4 fell4.
Theorem interval_fall120 :
 exists L rs a g b h dst,
 let rs':=after3 5 49 10 rs (N.to_nat a) in let y:=N.to_nat b in
 let r:=budget3 5 (last rs 0%Z) in
 List.length rs=2 /\ List.length rs'=4 /\
 ((32*p4 (odd4 1)<=Z.of_nat g)%Z /\ g<=N.to_nat rear) /\
 (p4 (third 5)<=2*Z.of_N (b-2))%Z /\ (p4 (depositSize 1)<=3*Z.of_nat h)%Z /\
 (2*Z.of_nat h<=p4 (even4 5))%Z /\
 ready4 5 49 10 rs (N.to_nat a) /\
 synced 5 (last rs' 0%Z) (Z.of_nat (y-2)) /\ allows3 5 r /\
 ready4 5 81 18 rs' y /\
 passesU 5 3 (balanceAt 5 105 24) (triple 5 81 18 rs' y) /\
 fell4 1 count5 48 81 18 L rs' y h r g beyond dst /\ c0 -[L3]->+ dst.
Proof.
 destruct (interval_contact (S (odd4 1)) (Nat.le_trans _ _ _ (odd_later 1) (Nat.le_succ_diag_r _)) deep_room) as (L & rs & a & g & b & h & c & Len & X & (G0 & Cap) & B & V &
   U & H & Sync & F & Ready & Pass & M & P).
 pose proof (enough4 1 g G0) as G.
 destruct (fall4 1 count5 48 81 18 L _ _ h _ g beyond c G M) as (dst & T & A).
 exists L,rs,a. exists g,b,h,dst. cbv zeta.
 split;[exact Len|]. split;[exact X|]. split;[exact (conj G Cap)|].
 split;[exact B|]. split;[exact V|]. split;[exact U|]. split;[exact H|]. split;[exact Sync|].
 exact (conj F (conj Ready (conj Pass (conj A (progress_trans _ _ _ _ P T))))).
Qed.

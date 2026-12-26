From BusyCoq Require BB62.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e626_close lin3i14_e626_close lin3e233_mark lin3e233_train lin3e277_rows lin3e279_rows lin3e366_train lin3e394_rows lin3e401_scale lin3e605_split lin3e626_kind lin3i14_e626_kind lin3e221_loop lin3e224_rear lin3e422_light lin3e525_relay lin3e526_path lin3e529_join lin3e540_touch lin3e582_path lin3e625_shift lin3i14_e626_cross lin3e626_leaf lin3e91_chain lin3e628_ratio lin3i14_e628_direct.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Definition wide_farHit s p e b ds ss r u x l c :=
 let q:=child_size ds in
 match s with
 | Swept one =>
   scales3 q (e-2) /\ 64<=p-2 /\ far_scale (sizeD q (e-2)) (farSize one p) /\
   (Z.of_nat b<=p4 (z3 q (e-2)))%Z /\ crossed_rows ds ss r u x l e b (suffix s p) c
 | _ => stableSize s p q /\ exists Rt,suffix s p=den Rt 0inf /\ stopped_rows ds ss r u x l Rt c
 end.
Lemma wide_direct_shift n Q d ds row ss u x s p e Rt c :
 let k:=level n in let r:=atDate k Q in let q:=child_size (d::ds) in
 let rho:=bres (leafReading (d::ds) (row::ss) r) in
 let z:=newRows (d::ds) (row::ss) r e in
 roomAt n Q -> shortPath d ds row ss r -> light_rows (d::ds) (row::ss) r ->
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x ->
 stableSize s p q -> suffix s p=den Rt 0inf ->
 stopped_rows (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) Rt c ->
 farReturn n Q s p q rho z c.
Proof.
 intros k r q rho z Room Short Light Carry G E T.
 destruct (wide_direct_closed s p _ _ _ _ _ _ _ _ G E Light T)
    as (R & R0 & Bs & b & a & Tail & Band & Low & Ge & Min & Run & Gap).
 destruct (shift_again n Q R u x R0 Bs b c d ds row ss r e a Room Carry Short Low Ge Min Run Gap)
    as (dst & P & End).
 exists R,(N.to_nat (a-2)),dst. exact (conj Tail (conj Band (conj P End))).
Qed.
Theorem wide_far_closed n Q s p e b d ds row ss u x c :
 let k:=level n in let r:=atDate k Q in
 let q:=contactScale s (child_size (d::ds)) e in
 let rho:=contactDigit s b (d::ds) (row::ss) r in
 let z:=newRows (d::ds) (row::ss) r e in
 roomAt n Q -> shortPath d ds row ss r -> light_rows (d::ds) (row::ss) r ->
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x ->
 wide_farHit s p e b (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) c ->
 farReturn n Q s p q rho z c.
Proof.
 intros k r q rho z Room Short Light Carry H. destruct s.
 1: { destruct H as (A & B & C & D & T).
   exact (cross_closed n one p Q e b c d ds row ss u x Light Room B C D Short A Carry T). }
 all: destruct H as (G & Rt & E & T);
    exact (wide_direct_shift n Q d ds row ss u x _ p e Rt c Room Short Light Carry G E T).
Qed.

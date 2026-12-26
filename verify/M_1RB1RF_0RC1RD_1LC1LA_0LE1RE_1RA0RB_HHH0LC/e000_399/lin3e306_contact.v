From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3r13_psi lin3r19_jump lin3e9_unit lin3e9_inv lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e41_tow lin3e213_train lin3e230_enter lin3e190_merge lin3e212_merge lin3e213_contact lin3e220_boundary lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e306_cross lin3e299_loose lin3e306_descend lin3e42_fast lin3e306_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition contact_mass P r h :=
 Z.to_nat (r+OGc (S P) (KR P) true-PEc (S P) (KR P) true-7+Z.of_nat h).
Lemma merged_data P r rho m h :
 (rho<LpN (PEof P))%N -> merge_values P r rho m -> 4<=h ->
 let q:=PEof P in let F:=evenF q in
 (rho<=maxSN F)%N /\ debt q rho (h-4)=deficit P r h /\
 mass F rho (N.to_nat m) (h-4)=contact_mass P r h.
Proof.
 intros J [O D] H q F.
 assert (A:(rho<=maxSN F)%N) by (change (rho<=LpN (PEof P)-1)%N;lia).
 pose proof (used_psi F rho rho (or_introl eq_refl) A (N.le_refl _)) as E.
 rewrite N.sub_diag in E.
 change (psi F rho=(128*4^Z.of_nat P*r+PEc (S P) (KR P) true)%Z) in D.
 split;[exact A|]. split.
 - unfold debt,deficit,lin3e212_merge.debit. unfold F,evenF in E,D. unfold evenF,q in *. lia.
 - replace ((128*4^Z.of_nat P+1)*r)%Z with (128*4^Z.of_nat P*r+r)%Z in O by ring.
   unfold mass,contact_mass. unfold psi in D. lia.
Qed.
Definition contact_at P r u l R :=
 let h:=left_gap P u in
 point (PEof P) (deficit P r h) (contact_mass P r h) l R.
Definition contact_info P r u :=
 let h:=left_gap P u in let q:=PEof P in let D:=deficit P r h in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\ ready q D (contact_mass P r h).
Theorem loose_contact d r s n G u Rt l :
 let P:=dP d in
 RegA P -> LvD d -> admissible_input d r -> short_gap P u ->
 (s<=2*LpN (S P))%N -> (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 contact_info P r u /\
 upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->+
 contact_at P r u (ls l (btoks [bigToken s n])) (den Rt 0inf).
Proof.
 intros P R H F B L E. destruct (exact_gap P u B) as [A W].
 destruct (loose_descend d r s n G u Rt l H L E F A) as (rho & m & X & M & Path).
 set (h:=left_gap P u) in *. set (q:=PEof P) in *.
 pose proof (deficit_band d r h R H F W) as T. cbv zeta in T. fold P q in T.
 destruct (merged_data _ _ _ _ h X M ltac:(lia)) as (C & Y & Z0).
 pose proof (signed_contact q rho (N.to_nat m) (h-4) 0 (ls l (btoks [bigToken s n])) (den Rt 0inf) C) as D.
 cbv zeta in D. fold P q in Y,Z0. rewrite Y,Z0 in D.
 destruct D as [Run Cut].
 destruct (select_contact _ _ _ _ _ _ _ Cut) as (_ & _ & _ & Ready).
 pose proof (four_pos q) as Pos.
 split.
 - split;[exact T|]. apply Ready. cbv zeta in T. clear - T Pos. lia.
 - eapply progress_evstep_trans;[exact Path|exact Run].
Qed.

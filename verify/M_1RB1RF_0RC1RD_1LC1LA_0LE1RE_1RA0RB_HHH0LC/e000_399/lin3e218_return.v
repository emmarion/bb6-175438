From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e213_train lin3e212_merge lin3e203_ret lin3e213_pair lin3e212_edge lin3e115_entry lin3e83_law lin3e215_cut lin3e216_gap lin3e203_parent lin3e201_apply lin3e216_five lin3e217_train lin3e218_space lin3e218_limit lin3e218_zero lin3e9_inv lin3m2_ahalf lin3w_wipe lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition residue0 z V h := free0 z V h - cOv (width0 z).
Definition frozen0 z g r := WOv (width0 z) *> [S0]^^g *> r.
Definition returned0 z V b l X h r :=
 walkS l [X] (N.of_nat (5+count0 z V b))
     (frozen0 z (residue0 z V h) r).
Lemma from_zero z V b l X h r :
 (200*p4 z<=Z.of_nat (free0 z V h))%Z ->
 (196*p4 z<=Z.of_nat (residue0 z V h))%Z /\
 zero0 z V b (ls l (btoks [X])) h r -[tm]->+ returned0 z V b l X h r.
Proof.
 intro R. set (q:=width0 z) in *.
 pose proof (proj1 (cOv_spec q)).
 pose proof (four_pos z).
 unfold residue0. fold q. split;[lia|].
 set (g:=free0 z V h-cOv q).
 pose proof (bc_ovf_x q 0 l (btoks [X]) (count0 z V b) g r (Lp_pos q)) as A.
 replace (usedF (FE q tE) 0 0+cOv q+g) with (free0 z V h) in A by
   (unfold usedF,g;rewrite Nat.sub_diag;cbn [Nat.mul Nat.add];lia).
 unfold zero0,scene,evenF. fold q.
 change 0%N with (N.of_nat 0). rewrite phiFN_eq. cbn [phiF fst snd].
 unfold returned0,walkS,residue0,frozen0. rewrite Nat2N.id. fold q g.
 unfold CHr in A. rewrite <- (app_nil_r (repeat Tp _)),rs_repP in A. exact A.
Qed.
Definition depth n := sizeV (t0 n)+S (height (S (S n)+2)).
Definition E2 ka a v g :=
 newDebt (sizeM ka) (countT ka) (margin ka a v) g.
Definition outputV n a v g :=
 let ka:=S (S n)+2 in
 trv (sizeV (t0 n)) (oddValue (S (height ka)) (E2 ka a v g)).
Definition outputB n a v rho k g :=
 let ka:=S (S n)+2 in
 massO (countT ka) (total ka a v rho k) g+trainMass (sizeV (t0 n)).
Definition oldToken ka a := Z.to_N (tok1 ka (i6K ka a)).
Definition stackOut n a v rho k g l h r :=
 returned0 (depth n) (outputV n a v g) (outputB n a v rho k g)
     l (oldToken (S (S n)+2) a) h r.
Theorem to_stack n a v rho k g l h r mid last dst :
 let ka:=S (S n)+2 in let t:=sizeV (t0 n) in
 let s:=mk6 *> end_train t h r in
 mergeTrace ka a v rho k l g s mid last ->
 PairInvO (S (height ka)) t (E2 ka a v g) (massO (countT ka) (total ka a v rho k) g)
   (waiting ka a l) (endpart h r) dst ->
 slack (depth n) h ->
 (196*p4 (depth n)<=Z.of_nat (residue0 (depth n) (outputV n a v g) h))%Z /\
 dst -[tm]->+ stackOut n a v rho k g l h r.
Proof.
 intros ka t s (_ & _ & _ & _ & _ & U & _) P A.
 destruct (older_sizes n) as (Q & _). fold ka t in Q.
 destruct (scale_room n) as (T & _). fold t in T.
 pose proof (four_pos 0) as Pos.
 pose proof (second_credit (sizeM ka) (countT ka) (margin ka a v) g t T
    ltac:(unfold height in Q;lia) ltac:(lia)) as Y.
 destruct (second_train n _ _ _ _ _ P) as (out & H & W).
 destruct (clear_dv (S (height ka)) t (E2 ka a v g) _ _ _ _ _ ltac:(lia) Y A W) as (G & M).
 destruct (from_zero (depth n) (outputV n a v g) (outputB n a v rho k g)
    l (oldToken ka a) h r G) as (B & D).
 split;[exact B|].
 eapply evstep_progress_trans;[exact H|]. eapply evstep_progress_trans;[exact M|exact D].
Qed.

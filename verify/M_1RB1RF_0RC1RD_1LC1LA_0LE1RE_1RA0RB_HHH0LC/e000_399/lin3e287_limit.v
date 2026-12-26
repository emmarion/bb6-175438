From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_gate lin3e257_forget.
Import ListNotations.
From L3 Require Import lin3e273_local lin3e257_jump lin3e257_peak lin3e287_orbit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition collision d (x:input) :=
 let '(r,(n,G,a,b)):=x in
 match a,b with
 | Some g,Some gf=>funds d (outR d r n) g gf
 | _,_=>True
 end.
Definition prices d q r v :=
 (sizeTest d (jumpR d r v (4*q-1))<=dM d)%Z /\
 forall i,i<q -> collision d (jumpR d r v (4*i+3)).
Lemma pay_split d x :
 payable d (fst x) (snd x) <-> (sizeTest d x<=dM d)%Z /\ collision d x.
Proof. destruct x as [r [[[n G] a] b]];reflexivity. Qed.
Lemma at_collision d x :
 (phaseR (snd x)=3 -> collision d x) -> collision d x.
Proof. destruct x as [r [[[n G] [g|]] [gf|]]];intro H;try exact I;exact (H eq_refl). Qed.
Local Opaque sizeTest atR collision jumpR.
Theorem price_equiv d r v q :
 (2<=dlam d)%Z -> nonneg d (r,v) -> phaseR v=0 -> 0<q ->
 (row_paid d r v (4*q) <-> prices d q r v).
Proof.
 intros L B C P. unfold prices. rewrite jump_exact by exact L. split.
 - intro T. split.
   + exact (proj1 (proj1 (pay_split d _) (T (4*q-1) ltac:(lia)))).
   + intros i I0. rewrite jump_exact by exact L.
     exact (proj2 (proj1 (pay_split d _) (T (4*i+3) ltac:(lia)))).
 - intros [M H] i I0. apply pay_split. split.
   + exact (Z.le_trans _ _ _ (peak d (r,v) i (4*q-1) L B ltac:(lia)) M).
   + apply at_collision. rewrite phase_at,C,Nat.add_0_l. intro E.
     pose proof (Nat.div_mod i 4 ltac:(lia)).
     specialize (H (i/4) ltac:(lia)). rewrite jump_exact in H by exact L.
     replace (4*(i/4)+3) with i in H by lia. exact H.
Qed.

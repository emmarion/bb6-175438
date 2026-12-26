From L3 Require lin3e105_skel lin3e111_marg lin3e20_zone lin3e41_tow lin3e42_fast lin3e525_tick lin3e565_seed lin3e565_tail lin3e566_core lin3e570_block lin3e570_row lin3e714_train lin3e722_price lin3e725_tag lin3e729_caller lin3e736_bare lin3e767_fund lin3e93_sweep lin3f27_link lin3f54_fee lin3f59_rows lin3h100_zone.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e105_skel lin3e111_marg lin3e525_tick lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e729_caller lin3e565_seed lin3e565_tail lin3e525_tick lin3e566_core lin3e722_price lin3e725_tag lin3e570_row lin3e570_block lin3e767_fund lin3e42_fast.
Local Open Scope nat_scope.
Definition feeForm (d:ldat) (r:Z) (u:nat) : Prop :=
 let P:=dP d in
 exists n y,returnFields d r u=(n,sixGap P,Some y,None) /\
  lin3h100_zone.between P (Pnx P) y /\ rN y=3 /\ (64*p4 P<Z.of_N y)%Z /\
  forall q,q<=lin3e714_train.limit P -> (BQ q<=Z.of_N y)%Z.
Theorem fee_alone d r u :
 let P:=dP d in
 RegA P -> P mod 4=0 -> (2<=dlam d)%Z -> u=S (thirdDate (thirdLength u)) ->
 (forall i,1<=i<u -> earlyPrice P (rowPrice d r i)) -> feeForm d r u.
Proof.
 intros P R D Lm Y Pay. unfold feeForm. fold P.
 assert (Pay':forall i,localDate (thirdLength u)<i<=localDate (thirdLength u)+4 -> earlyPrice P (rowPrice d r i)).
 { intros i I. apply Pay. unfold localDate,thirdDate in *. lia. }
 destruct (lin3f54_fee.phase_one_guard d r u lin3f27_link.FE R D Lm Y Pay') as [G _].
 specialize (G ltac:(discriminate)).
 pose proof (lin3e736_bare.gap_reserve d r (localDate (thirdLength u)) R D ltac:(intros i I;apply Pay';lia)) as T.
 rewrite (kept_gap d r (thirdLength u) Lm) in T. fold P in T.
 destruct (Pay' (thirdDate (thirdLength u)) ltac:(unfold thirdDate,localDate;lia)) as (X0 & X1 & _).
 destruct (lin3f54_fee.hold_fee P _ _ (proj1 R) T X0 X1) as [(Fl & Fu & Fr) Big].
 rewrite (phase_one d r u Y). fold P.
 do 2 eexists. split;[reflexivity|]. unfold slotFee. fold P.
 pose proof (lin3f27_link.p4_nonneg P) as N0.
 split;[split;[lia|exact Fu]|]. split;[exact Fr|]. split;[exact Big|exact Fl].
Qed.
Lemma basic_early d r u m v i :
 lin3f59_rows.basicRow (d,r,u,m,v) -> 1<=i<u -> earlyPrice (dP d) (rowPrice d r i).
Proof.
 intros (_ & _ & Pl & M & _ & F) I.
 destruct (price_bounds d r i (F i ltac:(lia))) as [L U].
 split;[exact L|]. split;[lia|].
 exact (plain_digit d r i (i/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)).
Qed.
Lemma basic_fee d r u m v :
 lin3f59_rows.basicRow (d,r,u,m,v) -> (2<=dlam d)%Z -> u=S (thirdDate (thirdLength u)) -> feeForm d r u.
Proof.
 intros B L Y. pose proof B as (_ & R & Pl & _).
 apply (fee_alone d r u R (proj1 (proj2 Pl)) L Y). intros i I. exact (basic_early d r u m v i B I).
Qed.

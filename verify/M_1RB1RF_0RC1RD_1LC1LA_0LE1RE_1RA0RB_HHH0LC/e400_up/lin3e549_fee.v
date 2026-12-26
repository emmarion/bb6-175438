From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e39_link lin3e41_tow lin3e237_value lin3e229_hit lin3e230_cost lin3e257_div lin3e271_full lin3e288_reserve lin3e42_fast lin3e34_tr lin3e516_price lin3e525_tick lin3e259_origin lin3e288_class.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition trainAt d x :=
 train_cost (dP d) (rbG (dlam d) (dkap d) x) (rcG (dlam d) (dkap d) x).
Definition fromRow d x :=
 token (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x).
Definition toRow d x G :=
 further (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x)
   (save (dP d) G (reG (dlam d) (dkap d) x) (rbG (dlam d) (dkap d) x)).
Definition payable4 d x :=
 let l:=dlam d in let k:=dkap d in
 0<=reG l k x /\ 0<=rbG l k x<=dM d /\ 0<=rcG l k x /\ 0<=rdG l k x.
Local Opaque token thirdGap bill.
Lemma train_eq d x :
 LvD d -> payable4 d x ->
 Z.of_N (trainAt d x)=hitCost (dP d) (rbG (dlam d) (dkap d) x) (rcG (dlam d) (dkap d) x).
Proof. intros D (_ & [B _] & C & _). exact (train_price d _ _ D B C). Qed.
Lemma fromRow_exact d x :
 LvD d -> payable4 d x -> 15*(fromRow d x-6)=income d x.
Proof.
 intros D H. unfold fromRow. rewrite (proj1 (exact_fees _ _ _)).
 unfold yield3,price3. rewrite train_eq by assumption.
 unfold income,EXG,Psi15G,g3G,hitCost. cbv zeta. ring.
Qed.
Local Transparent thirdGap bill.
Lemma toRow_exact d x G :
 LvD d -> RegA (dP d) -> payable4 d x -> rich (dP d) G ->
 15*toRow d x G=15*Z.of_N G+linkPhi d x.
Proof.
 intros D R H T. pose proof H as (A & [B U] & C & X).
 pose proof (max_width d D) as M.
 pose proof (proj2 (exact_fees (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x))) as F.
 unfold toRow,further,thirdGap.
 rewrite save_exact by (try assumption;lia).
 rewrite Z.mul_sub_distr_l,F. unfold bill,price3. rewrite train_eq by assumption.
 unfold linkPhi,phiG,gfG,EBG,Psi15G,g3G,hitCost,MRof,pc3. cbv zeta. ring.
Qed.

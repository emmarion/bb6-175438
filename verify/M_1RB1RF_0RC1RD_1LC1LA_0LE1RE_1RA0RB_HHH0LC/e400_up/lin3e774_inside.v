From L3 Require lin3b1_jump lin3e15_psi lin3e15_ucls lin3e27_merge lin3e28_merge lin3e35_hcr lin3e35_kap lin3e38_sz lin3e41_tow lin3e525_tick lin3e767_cross lin3e767_merge lin3e772_index lin3e772_merge lin3e774_clock lin3e774_land lin3e774_merge lin3e774_path lin3e774_residue lin3e774_switch lin3e9_unit lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_ucls lin3e35_kap lin3e38_sz lin3e41_tow lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR AP lin3e570_row.rowIn.
From L3 Require Import lin3e772_index lin3e772_merge.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_psi lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land lin3e35_hcr lin3e767_cross lin3e767_merge.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e774_path lin3e772_index lin3e772_merge lin3e38_sz lin3e774_merge.
Local Open Scope Z_scope.
Definition trainPrice d x :=
 let P:=dP d in
 0<=x /\ 15*chargeAt P x<=352*scale P /\
 (middle P x -> good P (dh d) (startT P x)).
Lemma train_limits d x :
 RegSz (dP d) -> trainPrice d x ->
 x<=AP (dP d) /\ chargeAt (dP d) x<=24*4^Z.of_nat (dP d).
Proof.
 intros R (_ & M & _).
 rewrite AP_R by exact R. pose proof (pow4_L (dP d)) as E.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (proj1 R). pose proof (LpN_lin (dP d)). unfold scale,chargeAt in *. lia.
Qed.
Lemma middle_merge d x a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> middle P x -> good P (dh d) (startT P x) ->
 contactData P x G a b ->
 exists i m,merges P a b G i m /\ costData P x i m.
Proof.
 intros P e G D R [Lo Hi] Good C.
 pose proof (index_from_contact _ _ _ _ D R C) as J. fold e P in J.
 destruct C as (Ha & Hg & B & U).
 pose proof (proj2 (proj2 (proj1 (proj2 (proj2 D))))) as Small. fold e in Small.
 assert (H:(LpN (S P)+1<a)%N).
 { destruct (N.le_gt_cases a (LpN (S P)+1)) as [A|A];[|exact A].
   pose proof (proj1 (bank_comparison _ _ _ _ R Ha J) A) as F. unfold edgeAt in F.
   pose proof (pow4_L P) as Q. rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q by lia.
   pose proof (LpN_lin P). pose proof (proj1 R). unfold scale in Hi. lia. }
 set (r:=(a-LpN (S P)-1)%N).
 assert (I:(1<=r<LpN (S P))%N) by (unfold r;lia).
 set (w:=blkN (S P) r).
 assert (K:okG w) by (apply blk_okG;exact (proj2 I)).
 assert (L:length w=S P) by apply blkN_length.
 assert (X:idx w=r) by (apply idx_blkN;exact (proj2 I)).
 assert (Y:Ev w=Z.of_N (bOf (S P) a)+Cw (S P) true).
 { assert (T:(LpN (S P) <? a)%N=true) by (apply N.ltb_lt;lia).
   pose proof (entry_Ev (S P) a (Z.of_N (bOf (S P) a)) 0) as F.
   rewrite T in F. specialize (F (proj1 I) (proj2 I) ltac:(lia)). unfold w,r. lia. }
 assert (Z:aim w G=startT P x).
 { unfold aim,startT,scale. pose proof (D0_R P R) as Q.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q by lia. unfold chargeAt. pose proof (LpN_pos P). lia. }
 destruct (proj1 (proj2 (proj2 Good))) as (Hh & Size & Sz & _).
 refine (finish_train P (dh d) a b G x w Hh Size Sz (conj Ha (conj Hg (conj B U))) K L ltac:(lia)
    ltac:(unfold r in *;lia) Y _).
 assert (C:clock P (startT P x) 0 P (aim w G)).
 { rewrite Z. apply first_clock. unfold startT. lia. }
 exact (run_clock P _ _ Good P 0 (S P) w G C ltac:(lia) ltac:(lia) K L ltac:(lia) Hg
    ltac:(pose proof (proj1 (proj2 Good));pose proof (scale_pos (S P));lia)).
Qed.

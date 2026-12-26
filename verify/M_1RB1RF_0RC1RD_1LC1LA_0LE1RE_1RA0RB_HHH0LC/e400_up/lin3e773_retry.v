From L3 Require lin3b1_jump lin3e15_ucls lin3e17_val lin3e17_valb lin3e20_asc lin3e20_zone lin3e38_sz lin3e41_tow lin3e525_tick lin3e767_cross lin3e767_merge lin3e772_bounds lin3e772_index lin3e772_merge lin3e773_drop lin3e773_lower lin3e9_inv lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e9_inv lin3e15_ucls lin3e20_asc lin3e20_zone lin3e38_sz lin3e41_tow lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e9_unit.AP lin3e570_row.rowIn.
From L3 Require Import lin3e17_val lin3e17_valb lin3e767_cross lin3e767_merge lin3e772_index lin3e772_bounds lin3e772_merge lin3e773_lower lin3e773_drop.
Local Open Scope Z_scope.
Lemma stay P a : usedTo P a a=0%N.
Proof.
 unfold usedTo,usedFN. rewrite N.sub_diag,N.sub_0_r. lia.
Qed.
Theorem retry_at d x a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> retryPrice d x -> x mod mZ (dh d)=dc d ->
 contactData P x G a b ->
 exists j rho v, (j<=a)%N /\ (j=a \/ j=LpN (S P)) /\ (usedTo P a j+6<=G)%N /\
   mergeB (S P) j (3*(a-j)+b)%N (G-usedTo P a j)%N (dtsN P)=Some (PEof P,rho,v) /\ costData P x rho v.
Proof.
 intros P e G D Sz [Pos Price] Mod C.
 assert (Now:forall i v,
   mergeB (S P) a b G (dtsN P)=Some (PEof P,i,v) /\ costData P x i v ->
   (a<=a)%N /\ (a=a \/ a=LpN (S P)) /\ (usedTo P a a+6<=G)%N /\
   mergeB (S P) a (3*(a-a)+b)%N (G-usedTo P a a)%N (dtsN P)=Some (PEof P,i,v) /\ costData P x i v).
 { intros i v M. rewrite stay,N.sub_0_r,N.sub_diag,N.mul_0_r,N.add_0_l.
   exact (conj (N.le_refl _) (conj (or_introl eq_refl) (conj (proj1 (proj2 C)) M))). }
 unfold retryBand in Price. cbv zeta in Price. fold P in Price.
 destruct Price as [High|[Large Max]].
 - destruct (merge_inside d x a b D Sz Mod C Pos (or_introl High)) as (i & v & M).
   exists a,i,v. exact (Now _ _ M).
 - pose proof (index_from_contact _ _ _ _ D Sz C) as B. fold e P in B.
   pose proof (proj2 (proj2 (proj1 (proj2 (proj2 D))))) as Small. fold e in Small.
   pose proof (proj1 C) as Ha. fold P in Ha.
   assert (Min:8*4^Z.of_nat P+4<chargeAt P x) by lia.
   destruct (N.le_gt_cases a (LpN (S P))) as [J|J].
   + pose proof (low_two P a x e Sz Small Ha B Max) as H.
     destruct (lower_merge d x a b G D Sz Mod C (conj H J) Min Max) as (i & v & M).
     exists a,i,v. exact (Now _ _ M).
   + set (L:=LpN (S P)).
     pose proof (drop_room P a x e Sz (conj J Ha) B Large) as H. fold L G in H.
     assert (E:(L<=a)%N) by (unfold L;lia).
     pose proof (move_contact _ _ _ _ _ _ C E H) as R.
     assert (I:(2<=L<=LpN (S P))%N).
     { unfold L. rewrite LpN_S. pose proof (LpN_pos P). lia. }
     destruct (lower_merge d x _ _ _ D Sz Mod R I Min Max) as (i & v & M).
     exists L,i,v. exact (conj E (conj (or_intror eq_refl) (conj H M))).
Qed.
Theorem retry_merge d x s n Y gs Bs a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> retryPrice d x -> x mod mZ (dh d)=dc d ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v,
   Crosses P s n Y gs Bs j m H /\
   mergeB (S P) j m H (dtsN P)=Some (PEof P,rho,v) /\ costData P x rho v.
Proof.
 intros P e G D Sz Price Mod Run C.
 destruct (retry_at d x a b D Sz Price Mod C) as (j & i & v & J & _ & H & M).
 do 3 eexists. exists i,v. split;[|exact M].
 exact (move_cross _ _ _ _ _ _ _ _ _ j Run J (N.le_trans _ _ _ (N.le_add_r _ _) H)).
Qed.

From L3 Require lin3b1_jump lin3e0_fastphi lin3e15_psi lin3e17_val lin3e17_valb lin3e20_asc lin3e20_zone lin3e27_merge lin3e28_merge lin3e32_val lin3e35_hcr lin3e35_kap lin3e38_sz lin3e525_tick lin3e702_cancel lin3e702_origin lin3e767_cross lin3e767_merge lin3e767_shift lin3e772_bounds lin3e772_index lin3e772_res lin3e773_drop lin3e773_lower lin3e773_retry lin3e774_clock lin3e774_merge lin3e774_residue lin3e774_switch lin3e774_train lin3e9_inv lin3e9_unit lin3s7_blk lin3v04_land.
From L3 Require Import lin3e15_psi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_val lin3e17_valb lin3e20_asc lin3e20_zone lin3e27_merge lin3e28_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e32_val lin3e525_tick lin3e767_cross lin3e767_merge lin3e767_shift.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR lin3e570_row.rowIn.
From L3 Require Import lin3e774_merge lin3e774_residue lin3e28_merge lin3e772_res lin3e774_clock lin3e774_switch lin3e774_train lin3e35_hcr lin3e772_bounds lin3e772_index lin3e773_drop lin3e773_lower lin3e773_retry lin3e702_origin lin3e702_cancel lin3e767_shift lin3e767_cross lin3e38_sz lin3e32_val lin3e35_kap lin3v04_land.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Section Datum.
Variables (P:nat) (e:N) (k0 h:nat) (c:Z).
Hypothesis RS : RegSz P.
Hypothesis Small : (e<=100)%N.
Hypothesis Win : mwin true P k0 h
  (Z.to_N ((12*Z.of_nat P+16+4*c) mod 4^Z.of_nat (S (S h))))=true.
Let G:=(sixGap P-e)%N.
Lemma offset_windowB hb x :
 x mod mZ h=c ->
 mwin true P k0 h (Z.to_N ((offset P hb (KR P) x) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros Mod.
 assert (A:mwin true P k0 h
   (Z.to_N ((offset P hb (KR P) c) mod 4^Z.of_nat (S (S h))))=true).
 { destruct hb.
   - unfold offset. rewrite (D0_R P RS). exact Win.
   - pose proof (window_size _ _ _ _ _ Win) as U.
     replace (offset P false (KR P) c)
     with (12*Z.of_nat P+16+4*c+(-4^Z.of_nat (P-h))*4^Z.of_nat (S (S h))).
     + rewrite Z.mod_add by (apply Z.pow_nonzero;lia). exact Win.
     + rewrite Z.mul_opp_l, <-Z.pow_add_r by lia.
       replace (Z.of_nat (P-h)+Z.of_nat (S (S h))) with (Z.of_nat (S (S P))) by lia.
       unfold offset. rewrite origin_shift. pose proof (D0_R P RS). lia. }
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as B.
 rewrite Mod in B.
 replace (offset P hb (KR P) x)
 with (offset P hb (KR P) c+(x/mZ h)*4^Z.of_nat (S (S h))).
 - rewrite Z.mod_add by (apply Z.pow_nonzero;lia). exact A.
 - rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia. fold (mZ h).
   unfold offset. rewrite B at 2. ring.
Qed.
Lemma index_from_contactB x a b :
 contactData P x G a b ->
 Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N e.
Proof.
 intros (_ & _ & B & _).
 pose proof (ample P RS) as H. unfold G,sixGap in B. unfold sixGap in H.
 rewrite lin3e0_fastphi.LpF_eq in B,H. lia.
Qed.
Theorem merge_insideB x a b :
 x mod mZ h=c -> contactData P x G a b ->
 0<=x -> mergeRange P e x ->
 exists rho m,mergeB (S P) a b G (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros Mod C Pos Range.
 pose proof (index_from_contactB _ _ _ C) as J.
 destruct C as (Ha & Hg & B & U).
 set (hb:=(LpN (S P) <? a)%N).
 destruct (in_range P a x e RS Small Ha J Pos Range) as (R & L & Floor).
 fold hb in R,L,Floor.
 pose proof (hit_offset P a G (KR P) x R Hg B) as E.
 pose proof (offset_windowB hb x Mod) as W.
 rewrite <- (bank_offset P hb x RS) in L,Floor.
 assert (M:4-8*4^Z.of_nat P<offset P hb (KR P) x).
 { assert (1<=4^Z.of_nat P) by (apply (Z.pow_le_mono_r 4 0);lia). lia. }
 destruct (signed_win true P k0 h a b G _ R Hg E M Floor W)
   as (q & rho & m & EM).
 assert (E0:(S P-1)%nat=P) by lia.
 assert (EM':mergeB (S P) a b G (dtsN (S P-1))=Some (q,rho,m)) by (rewrite E0;exact EM).
 destruct (mergeG_bOf (S P) a b G q rho m (KR P) x EM' ltac:(rewrite E0;exact B) U)
   as (Eq & OG & PE). cbv zeta in OG,PE. rewrite E0 in OG,PE.
 replace (2*S P+2)%nat with (PEof P) in Eq by (unfold PEof;lia). subst q.
 exists rho,m. split;[exact EM|]. fold hb in OG,PE.
 destruct hb;[exact (conj OG PE)|].
 pose proof (proj1 RS).
 rewrite same_OG in OG by lia. rewrite same_PE in PE by lia. exact (conj OG PE).
Qed.
Theorem lower_mergeB x a b G' :
 let X:=4^Z.of_nat P in
 x mod mZ h=c -> contactData P x G' a b ->
 (2<=a<=LpN (S P))%N ->
 8*X+4<chargeAt P x -> 15*chargeAt P x<=352*X ->
 exists rho m,mergeB (S P) a b G' (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros X Mod (Ha & Hg & B & U) J Min Max. unfold X in *.
 set (hb:=(LpN (S P) <? a)%N).
 assert (R:(1<=(if hb then a-LpN (S P)-1 else a-1)<LpN (S P))%N).
 { unfold hb. destruct (N.ltb_spec (LpN (S P)) a);lia. }
 pose proof (hit_offset P a G' (KR P) x R Hg B) as E.
 pose proof (offset_windowB hb x Mod) as W.
 assert (Low:hb=false) by (apply N.ltb_ge;exact (proj2 J)).
 assert (M:4-8*4^Z.of_nat P<offset P hb (KR P) x).
 { rewrite bank_offset,Low by exact RS. unfold budgetAt. lia. }
 assert (Floor:15*offset P hb (KR P) x<=112*4^Z.of_nat P).
 { rewrite bank_offset,Low by exact RS. unfold budgetAt. lia. }
 destruct (signed_win true P k0 h a b G' _ R Hg E M Floor W)
   as (q & rho & m & EM).
 assert (E0:(S P-1)%nat=P) by lia.
 assert (EM':mergeB (S P) a b G' (dtsN (S P-1))=Some (q,rho,m)) by (rewrite E0;exact EM).
 destruct (mergeG_bOf (S P) a b G' q rho m (KR P) x EM' ltac:(rewrite E0;exact B) U)
   as (Eq & OG & PE). cbv zeta in OG,PE. rewrite E0 in OG,PE.
 replace (2*S P+2)%nat with (PEof P) in Eq by (unfold PEof;lia). subst q.
 exists rho,m. split;[exact EM|]. fold hb in OG,PE.
 rewrite Low in OG,PE.
 pose proof (proj1 RS).
 rewrite same_OG in OG by lia. rewrite same_PE in PE by lia. exact (conj OG PE).
Qed.
Theorem retry_atB x a b :
 0<=x -> retryBand P x -> x mod mZ h=c ->
 contactData P x G a b ->
 exists j rho v, (j<=a)%N /\ (j=a \/ j=LpN (S P)) /\ (usedTo P a j+6<=G)%N /\
   mergeB (S P) j (3*(a-j)+b)%N (G-usedTo P a j)%N (dtsN P)=Some (PEof P,rho,v) /\ costData P x rho v.
Proof.
 intros Pos Price Mod C.
 assert (Now:forall i v,
   mergeB (S P) a b G (dtsN P)=Some (PEof P,i,v) /\ costData P x i v ->
   (a<=a)%N /\ (a=a \/ a=LpN (S P)) /\ (usedTo P a a+6<=G)%N /\
   mergeB (S P) a (3*(a-a)+b)%N (G-usedTo P a a)%N (dtsN P)=Some (PEof P,i,v) /\ costData P x i v).
 { intros i v M. rewrite stay,N.sub_0_r,N.sub_diag,N.mul_0_r,N.add_0_l.
   exact (conj (N.le_refl _) (conj (or_introl eq_refl) (conj (proj1 (proj2 C)) M))). }
 unfold retryBand in Price. cbv zeta in Price.
 destruct Price as [High|[Large Max]].
 - destruct (merge_insideB x a b Mod C Pos (or_introl High)) as (i & v & M).
   exists a,i,v. exact (Now _ _ M).
 - pose proof (index_from_contactB _ _ _ C) as B.
   pose proof (proj1 C) as Ha.
   assert (Min:8*4^Z.of_nat P+4<chargeAt P x) by lia.
   destruct (N.le_gt_cases a (LpN (S P))) as [J|J].
   + pose proof (low_two P a x e RS Small Ha B Max) as H.
     destruct (lower_mergeB x a b G Mod C (conj H J) Min Max) as (i & v & M).
     exists a,i,v. exact (Now _ _ M).
   + set (L:=LpN (S P)).
     pose proof (drop_room P a x e RS (conj J Ha) B Large) as H. fold L G in H.
     assert (E:(L<=a)%N) by (unfold L;lia).
     pose proof (move_contact _ _ _ _ _ _ C E H) as R.
     assert (I:(2<=L<=LpN (S P))%N).
     { unfold L. rewrite LpN_S. pose proof (LpN_pos P). lia. }
     destruct (lower_mergeB x _ _ _ Mod R I Min Max) as (i & v & M).
     exists L,i,v. exact (conj E (conj (or_intror eq_refl) (conj H M))).
Qed.
Theorem retry_mergeB x s n Y gs Bs a b :
 0<=x -> retryBand P x -> x mod mZ h=c ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v,
   Crosses P s n Y gs Bs j m H /\
   mergeB (S P) j m H (dtsN P)=Some (PEof P,rho,v) /\ costData P x rho v.
Proof.
 intros Pos Price Mod Run C.
 destruct (retry_atB x a b Pos Price Mod C) as (j & i & v & J & _ & H & M).
 do 3 eexists. exists i,v. split;[|exact M].
 exact (move_cross _ _ _ _ _ _ _ _ _ j Run J (N.le_trans _ _ _ (N.le_add_r _ _) H)).
Qed.
Lemma middle_mergeB x a b :
 middle P x -> goodE P h (startT P x) ->
 contactData P x G a b ->
 exists i m,merges P a b G i m /\ costData P x i m.
Proof.
 intros [Lo Hi] Good C. pose proof RS as R.
 pose proof (index_from_contactB _ _ _ C) as J.
 destruct C as (Ha & Hg & B & U).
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
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q by lia. unfold chargeAt. pose proof (LpN_pos P).
   unfold G,sixGap in *. rewrite lin3e0_fastphi.LpF_eq in *. pose proof (ample P R) as Am.
   unfold sixGap in Am. rewrite lin3e0_fastphi.LpF_eq in Am. lia. }
 destruct (proj1 (proj2 (proj2 Good))) as (Hh & Size & Sz & _).
 refine (finish_train P h a b G x w Hh Size Sz (conj Ha (conj Hg (conj B U))) K L ltac:(lia)
    ltac:(unfold r in *;lia) Y _).
 assert (C:clock P (startT P x) 0 P (aim w G)).
 { rewrite Z. apply first_clock. unfold startT. lia. }
 exact (run_clockE P _ _ Good P 0 (S P) w G C ltac:(lia) ltac:(lia) K L ltac:(lia) Hg
    ltac:(pose proof (proj1 (proj2 Good));pose proof (scale_pos (S P));lia)).
Qed.
Definition trainPriceB x :=
 0<=x /\ 15*chargeAt P x<=352*scale P /\
 (middle P x -> goodE P h (startT P x)).
Theorem train_mergeB x s n Y gs Bs a b :
 trainPriceB x -> x mod mZ h=c ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v, Crosses P s n Y gs Bs j m H /\
   merges P j m H rho v /\ costData P x rho v.
Proof.
 intros [Pos [Max Good]] M Run C.
 destruct (Z_le_gt_dec (15*chargeAt P x) (112*scale P)) as [Sm|Large].
 - destruct (merge_insideB x a b M C Pos (or_introl Sm)) as (i & v & EM & Cost).
   exists a,b,G,i,v. exact (conj Run (conj (raw_merge _ _ _ _ _ _ EM) Cost)).
 - destruct (Z_lt_ge_dec (chargeAt P x) (8*scale P+3*Z.of_nat P+12)) as [Low|High].
   + assert (U:middle P x) by (unfold middle;lia).
     destruct (middle_mergeB _ _ _ U (Good U) C) as (i & v & W).
     exists a,b,G,i,v. exact (conj Run W).
   + assert (B:retryBand P x) by (right;unfold scale in *;split;lia).
     destruct (retry_mergeB _ _ _ _ _ _ _ _ Pos B M Run C) as (j & m & H & i & v & W & EM & Cost).
     exists j,m,H,i,v. exact (conj W (conj (raw_merge _ _ _ _ _ _ EM) Cost)).
Qed.
End Datum.

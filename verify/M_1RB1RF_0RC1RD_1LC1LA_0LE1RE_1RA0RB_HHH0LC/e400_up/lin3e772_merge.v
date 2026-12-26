From L3 Require lin3b1_jump lin3e0_fastphi lin3e15_ucls lin3e17_val lin3e17_valb lin3e20_zone lin3e28_merge lin3e32_val lin3e38_sz lin3e41_tow lin3e525_tick lin3e702_cancel lin3e767_cross lin3e767_merge lin3e767_shift lin3e772_bounds lin3e772_index lin3e772_res lin3e9_inv lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e15_ucls lin3e20_zone lin3e38_sz lin3e41_tow lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR AP lin3e570_row.rowIn.
From L3 Require Import lin3e17_val lin3e17_valb lin3e28_merge lin3e32_val lin3e702_cancel lin3e767_shift lin3e767_cross lin3e767_merge lin3e772_res lin3e772_index lin3e772_bounds.
Local Open Scope Z_scope.
Lemma offset_window d hb x :
 let P:=dP d in let h:=dh d in
 LvD d -> x mod mZ h=dc d ->
 mwin (dent d) P (dk0 d) h
  (Z.to_N ((offset P hb (KR P) x) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros P h D Mod.
 assert (A:mwin (dent d) P (dk0 d) h
   (Z.to_N ((offset P hb (KR P) (dc d)) mod 4^Z.of_nat (S (S h))))=true).
 { destruct hb;[|exact (shifted_window d D)].
   destruct D as (_ & _ & _ & _ & _ & _ & E & W & _). rewrite E in W. exact W. }
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as B.
 rewrite Mod in B.
 replace (offset P hb (KR P) x)
 with (offset P hb (KR P) (dc d)+(x/mZ h)*4^Z.of_nat (S (S h))).
 - rewrite Z.mod_add by (apply Z.pow_nonzero;lia). exact A.
 - rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia. fold (mZ h).
   unfold offset. rewrite B at 2. ring.
Qed.
Lemma index_from_contact d x a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> contactData P x G a b ->
 Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N e.
Proof.
 intros P e G D Sz (_ & _ & B & _).
 pose proof (proj2 (proj2 (proj1 (proj2 (proj2 D))))) as Small. fold e in Small.
 pose proof (ample P Sz) as H. unfold G,sixGap in B. unfold sixGap in H.
 rewrite lin3e0_fastphi.LpF_eq in B,H. lia.
Qed.
Theorem merge_inside d x a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> x mod mZ (dh d)=dc d -> contactData P x G a b ->
 0<=x -> mergeRange P e x ->
 exists rho m,mergeB (S P) a b G (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros P e G D Sz Mod C Pos Range.
 pose proof (index_from_contact _ _ _ _ D Sz C) as J.
 destruct C as (Ha & Hg & B & U).
 pose proof (proj2 (proj2 (proj1 (proj2 (proj2 D))))) as Small.
 set (hb:=(LpN (S P) <? a)%N).
 destruct (in_range P a x e Sz Small Ha J Pos Range) as (R & L & Floor).
 fold hb in R,L,Floor.
 pose proof (hit_offset P a G (KR P) x R Hg B) as E.
 pose proof (offset_window d hb x D Mod) as W. fold P in W.
 rewrite <- (bank_offset P hb x Sz) in L,Floor.
 assert (M:4-8*4^Z.of_nat P<offset P hb (KR P) x).
 { assert (1<=4^Z.of_nat P) by (apply (Z.pow_le_mono_r 4 0);lia). lia. }
 destruct (signed_win (dent d) P (dk0 d) (dh d) a b G _ R Hg E M Floor W)
   as (q & rho & m & EM).
 assert (E0:(S P-1)%nat=P) by lia.
 assert (EM':mergeB (S P) a b G (dtsN (S P-1))=Some (q,rho,m)) by (rewrite E0;exact EM).
 destruct (mergeG_bOf (S P) a b G q rho m (KR P) x EM' ltac:(rewrite E0;exact B) U)
   as (Eq & OG & PE). cbv zeta in OG,PE. rewrite E0 in OG,PE.
 replace (2*S P+2)%nat with (PEof P) in Eq by (unfold PEof;lia). subst q.
 exists rho,m. split;[exact EM|]. fold hb in OG,PE.
 destruct hb;[exact (conj OG PE)|].
 pose proof (proj1 Sz).
 rewrite same_OG in OG by lia. rewrite same_PE in PE by lia. exact (conj OG PE).
Qed.

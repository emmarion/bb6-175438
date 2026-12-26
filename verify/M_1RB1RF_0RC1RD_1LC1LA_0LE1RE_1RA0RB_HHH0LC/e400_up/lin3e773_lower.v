From L3 Require lin3b1_jump lin3e17_val lin3e17_valb lin3e20_zone lin3e32_val lin3e35_hcr lin3e35_kap lin3e38_sz lin3e41_tow lin3e702_cancel lin3e767_cross lin3e767_merge lin3e772_index lin3e772_merge lin3e772_res lin3e9_inv lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone lin3e35_kap lin3e38_sz lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR AP lin3e570_row.rowIn.
From L3 Require Import lin3e17_val lin3e17_valb lin3e32_val lin3e702_cancel lin3e767_cross lin3e767_merge lin3e772_res lin3e772_index lin3e35_hcr lin3e772_merge.
Local Open Scope Z_scope.
Definition retryBand P x :=
 let A:=chargeAt P x in let X:=4^Z.of_nat P in
 15*A<=112*X \/ (8*X+3*Z.of_nat P+12<=A /\ 15*A<=352*X).
Definition retryPrice d x := 0<=x /\ retryBand (dP d) x.
Lemma retry_limits d x :
 RegSz (dP d) -> retryPrice d x ->
 x<=AP (dP d) /\ chargeAt (dP d) x<=24*4^Z.of_nat (dP d).
Proof.
 intros R [_ M]. unfold retryBand in M. cbv zeta in M.
 rewrite AP_R by exact R. pose proof (pow4_L (dP d)) as E.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (proj1 R). pose proof (LpN_lin (dP d)). unfold chargeAt in *. lia.
Qed.
Theorem lower_merge d x a b G :
 let P:=dP d in let X:=4^Z.of_nat P in
 LvD d -> RegSz P -> x mod mZ (dh d)=dc d -> contactData P x G a b ->
 (2<=a<=LpN (S P))%N ->
 8*X+4<chargeAt P x -> 15*chargeAt P x<=352*X ->
 exists rho m,mergeB (S P) a b G (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros P X D Sz Mod (Ha & Hg & B & U) J Min Max. unfold X in *.
 set (hb:=(LpN (S P) <? a)%N).
 assert (R:(1<=(if hb then a-LpN (S P)-1 else a-1)<LpN (S P))%N).
 { unfold hb. destruct (N.ltb_spec (LpN (S P)) a);lia. }
 pose proof (hit_offset P a G (KR P) x R Hg B) as E.
 pose proof (offset_window d hb x D Mod) as W. fold P in W.
 assert (Low:hb=false) by (apply N.ltb_ge;exact (proj2 J)).
 assert (M:4-8*4^Z.of_nat P<offset P hb (KR P) x).
 { rewrite bank_offset,Low by exact Sz. unfold budgetAt. lia. }
 assert (Floor:15*offset P hb (KR P) x<=112*4^Z.of_nat P).
 { rewrite bank_offset,Low by exact Sz. unfold budgetAt. lia. }
 destruct (signed_win (dent d) P (dk0 d) (dh d) a b G _ R Hg E M Floor W)
   as (q & rho & m & EM).
 assert (E0:(S P-1)%nat=P) by lia.
 assert (EM':mergeB (S P) a b G (dtsN (S P-1))=Some (q,rho,m)) by (rewrite E0;exact EM).
 destruct (mergeG_bOf (S P) a b G q rho m (KR P) x EM' ltac:(rewrite E0;exact B) U)
   as (Eq & OG & PE). cbv zeta in OG,PE. rewrite E0 in OG,PE.
 replace (2*S P+2)%nat with (PEof P) in Eq by (unfold PEof;lia). subst q.
 exists rho,m. split;[exact EM|]. fold hb in OG,PE.
 rewrite Low in OG,PE.
 pose proof (proj1 Sz).
 rewrite same_OG in OG by lia. rewrite same_PE in PE by lia. exact (conj OG PE).
Qed.

From L3 Require lin3b1_jump lin3e0_fastphi lin3e15_ucls lin3e17_val lin3e17_valb lin3e20_zone lin3e27_merge lin3e32_val lin3e38_sz lin3e41_tow lin3e525_tick lin3e702_cancel lin3e767_cross lin3e767_low lin3e767_res lin3e767_shift lin3e9_inv lin3e9_unit lin3r13_psi lin3t_round.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e15_ucls lin3e20_zone lin3e38_sz lin3e41_tow lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR AP lin3e570_row.rowIn.
From L3 Require Import lin3t_round lin3r13_psi lin3e17_val lin3e17_valb lin3e27_merge lin3e32_val lin3e702_cancel lin3e767_shift lin3e767_cross lin3e767_res lin3e767_low.
Local Open Scope Z_scope.
Definition costData P x rho m :=
 (3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true) /\
 (psi (FE (PEof P) tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true).
Theorem slot_merge d x a b :
 let P:=dP d in let G:=(sixGap P-ue (dcl d))%N in
 LvD d -> RegSz P -> shiftedPrice P x -> x mod mZ (dh d)=dc d ->
 contactData P x G a b ->
 exists rho m,mergeB (S P) a b G (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros P G D Sz Band Mod (Ha & Hg & B & U).
 pose proof (proj2 (proj2 (proj1 (proj2 (proj2 D))))) as Small.
 assert (J:Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N (ue (dcl d))).
 { pose proof (ample P Sz) as H. unfold G,sixGap in B. unfold sixGap in H.
   rewrite lin3e0_fastphi.LpF_eq in B,H. lia. }
 pose proof (low_index P a x _ Sz Small Ha J (proj1 Band) (proj2 Band)) as Bounds.
 assert (Hb:(LpN (S P) <? a)%N=false) by (apply N.ltb_ge;lia).
 destruct (variable_res (dent d) P (dk0 d) (dh d) a b G (KR P) x (dc d)) as (q & rho & m & EM).
 - rewrite Hb. lia.
 - rewrite Hb. lia.
 - exact Hg.
 - exact B.
 - rewrite Hb. exact (low_band _ _ Sz Band).
 - exact Mod.
 - rewrite Hb. exact (shifted_window d D).
 - assert (E:(S P-1)%nat=P) by lia.
   assert (EM':mergeB (S P) a b G (dtsN (S P-1))=Some (q,rho,m)) by (rewrite E;exact EM).
   destruct (mergeG_bOf (S P) a b G q rho m (KR P) x EM' ltac:(rewrite E;exact B) U)
     as (Eq & OG & PE). cbv zeta in OG,PE. rewrite E,Hb in OG,PE.
   assert (K:(1<=P)%nat) by (pose proof (proj1 Sz);lia).
   rewrite same_OG in OG by exact K. rewrite same_PE in PE by exact K.
   replace (2*S P+2)%nat with (PEof P) in Eq by (unfold PEof;lia). subst q.
   exists rho,m. exact (conj EM (conj OG PE)).
Qed.

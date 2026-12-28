(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e15_to_e17_bval e22_aend_to_aend e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e772_res.
Import lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_val lin3e17_valb lin3e19_can lin3e22_climb lin3e27_merge lin3e28_merge.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma p4_NZ p : Z.of_N (p4 p)=4^Z.of_nat p.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
Lemma window_sign ent p k0 jw d :
 let M:=4^Z.of_nat (S (S jw)) in
 mwin ent p k0 jw (Z.to_N (d mod M))=true ->
 (S (S jw)<=p)%nat /\ d mod M<>0.
Proof.
 intros M H. unfold mwin in H. cbv zeta in H.
 repeat match goal with H:(_ && _)%bool=true |- _ => apply Bool.andb_true_iff in H as [? ?] end.
 repeat match goal with H:Nat.leb _ _=true |- _ => apply Nat.leb_le in H end.
 split;[lia|]. intro E. rewrite E in *. discriminate.
Qed.
Theorem signed_win ent p k0 jw s n G d :
 let q:=S p in let hb:=(LpN q <? s)%N in
 let rho:=if hb then (s-LpN q-1)%N else (s-1)%N in
 let X:=4^Z.of_nat p in let M:=4^Z.of_nat (S (S jw)) in
 (1<=rho<LpN q)%N -> (6<=G)%N ->
 Ev (blkN q rho)-Z.of_N (G-2)=8*X-d ->
 4-8*X<d -> 15*d<=112*X ->
 mwin ent p k0 jw (Z.to_N (d mod M))=true ->
 exists PE rhoE nE,mergeB q s n G (dtsN p)=Some (PE,rhoE,nE).
Proof.
 intros q hb rho X M [R L] H E U B W.
 destruct (window_sign ent p k0 jw d W) as [A N0]. fold M in N0.
 assert (P:0<M) by (unfold M;apply Z.pow_pos_nonneg;lia).
 pose proof (Z.mod_pos_bound d M P) as Bound.
 assert (T:0<=8*X-d) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat p) ltac:(clear - Bound M P;lia) ltac:(clear - Bound M N0 P;lia));unfold X in *;(clear - B Bound E H M N0 P U X q rho;lia)).
 assert (Scale:X=4^Z.of_nat (p-S (S jw))*M).
 { unfold X,M. rewrite <-Z.pow_add_r by lia. f_equal;(clear - A Bound H M N0 P;lia). }
 refine (slope_win ent p k0 jw s n G (Z.to_N (8*X-d)) (Z.to_N (d mod M)) R L H _ _ _ _ _ W).
 - rewrite Z2N.id by exact T. exact E.
 - apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by exact T. fold X. clear - B Bound M P X;lia.
 - apply N2Z.inj_lt. rewrite N2Z.inj_add,Z2N.id,p4_NZ by exact T.
   rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by (clear - Bound M N0 P;lia). fold X. lia.
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact (proj2 Bound).
 - apply N2Z.inj. rewrite N2Z.inj_mod by (pose proof (p4_pos (S (S jw)));lia).
   rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite Z2N.id,p4_NZ by lia;fold M;lia).
   rewrite !p4_NZ,!Z2N.id by (clear - Bound M N0 P T X;lia). fold M.
   replace (8*X-d) with (-d+(8*4^Z.of_nat (p-S (S jw)))*M) by (rewrite Scale;ring).
   rewrite Z.mod_add by lia. apply Z.mod_opp_l_nz;(clear - Bound M N0 P;lia).
Qed.
Definition offset p hb K r :=
 2*4^Z.of_nat (S p)-(K+Cw (S p) hb)+Z.of_N (6*LpN p-6)+4*r.
Lemma hit_offset p s G K r :
 let q:=S p in let hb:=(LpN q <? s)%N in
 let rho:=if hb then (s-LpN q-1)%N else (s-1)%N in
 (1<=rho<LpN q)%N -> (6<=G)%N ->
 Z.of_N (bOf q s)+(6*Z.of_N (LpN p)-4-Z.of_N G)=K-4*r ->
 Ev (blkN q rho)-Z.of_N (G-2)=8*4^Z.of_nat p-offset p hb K r.
Proof.
 intros q hb rho [R L] H B.
 pose proof (entry_Ev q s (Z.of_N (bOf q s)) 0 R L ltac:(clear;lia)) as E.
 fold hb rho in E. rewrite E. unfold offset. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 fold q. pose proof (LpN_pos p). lia.
Qed.
End lin3e772_res.

Module lin3e772_index.
Import lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e16_turn lin3e35_hcr lin3e35_size lin3e38_sz
 lin3e702_origin lin3e772_res.
Definition chargeAt P x := 12*Z.of_nat P+16+4*x.
Definition edgeAt P (e:N) := 16*4^Z.of_nat P+3*Z.of_nat P-Z.of_N e.
Definition budgetAt P (hb:bool) x :=
 chargeAt P x - (if hb then 0 else 16*4^Z.of_nat P).
Lemma bank_offset P hb x : RegSz P -> offset P hb (KR P) x=budgetAt P hb x.
Proof.
 intro R. unfold offset,budgetAt,chargeAt.
 destruct hb;[rewrite D0_R by exact R;ring|].
 pose proof (D0_R _ R). rewrite origin_shift.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in H by lia. lia.
Qed.
Lemma between P s x e :
 RegSz P -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 psi (FO (S P) tE) s-psi (FO (S P) tE) (LpN (S P)+1)=edgeAt P e-chargeAt P x.
Proof.
 intros K S0 B. unfold edgeAt,chargeAt.
 pose proof (bOf_psi _ _ S0) as E. rewrite B in E.
 pose proof (psiO_L1_gen P) as W.
 rewrite (psiO_R P K),uE_zero,(cQ_R P K),(KR_R P K) in E.
 rewrite (proj1 (proj2 (proj2 (proj2 K)))) in W.
 pose proof (pow4_L P) as R. rewrite Nat2Z.inj_succ,Z.pow_succ_r in R by lia.
 pose proof (LpN_S P) as LL.
 lia.
Qed.
Lemma bank_comparison P s x e :
 RegSz P -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 ((s<=LpN (S P)+1)%N -> edgeAt P e<=chargeAt P x) /\
 ((LpN (S P)+1<=s)%N -> chargeAt P x<=edgeAt P e).
Proof.
 intros R S0 B. pose proof (between _ _ _ _ R S0 B) as E.
 pose proof (LpN_pos (S P)). split;intro Hs.
 - pose proof (psi_mono (FO (S P) tE) (LpN (S P)+1) (LpN (S P)+1-s)
   (or_introl eq_refl) ltac:(change (LpN (S P)+1<=2*LpN (S P))%N;lia) ltac:(lia)) as M.
   replace (LpN (S P)+1-(LpN (S P)+1-s))%N with s in M by lia. lia.
 - pose proof (psi_mono (FO (S P) tE) s (s-(LpN (S P)+1)) (or_introl eq_refl) S0 ltac:(lia)) as M.
   replace (s-(s-(LpN (S P)+1)))%N with (LpN (S P)+1)%N in M by lia. lia.
Qed.
End lin3e772_index.

Module lin3e772_bounds.
Import lin3b1_jump lin3r13_psi lin3e9_unit lin3e9_inv lin3e16_turn lin3e35_kap lin3e35_hcr lin3e38_sz lin3e772_index.
Definition mergeRange P e x :=
 let A:=chargeAt P x in let X:=4^Z.of_nat P in
 15*A<=112*X \/ (edgeAt P e<A /\ 15*A<=352*X).
Lemma low_two P s x e :
 RegSz P -> (e<=100)%N -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 15*chargeAt P x<=352*4^Z.of_nat P -> (2<=s)%N.
Proof.
 intros K Small S0 B H. unfold chargeAt in H.
 pose proof (bOf_psi _ _ S0) as E. rewrite B in E.
 rewrite (psiO_R P K),uE_zero,(cQ_R P K),(KR_R P K) in E.
 pose proof (pow4_L P) as R. rewrite Nat2Z.inj_succ,Z.pow_succ_r in R by lia.
 pose proof (proj1 K). pose proof (LpN_lin P). unfold psi at 1 in E. lia.
Qed.
Lemma in_range P s x e :
 let hb:=(LpN (S P) <? s)%N in
 let rho:=(if hb then s-LpN (S P)-1 else s-1)%N in
 RegSz P -> (e<=100)%N -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 0<=x -> mergeRange P e x ->
 (1<=rho<LpN (S P))%N /\
 0<=budgetAt P hb x /\ 15*budgetAt P hb x<=112*4^Z.of_nat P.
Proof.
 intros hb rho K Small S0 B Pos C.
 destruct (bank_comparison _ _ _ _ K S0 B) as [Lo Hi].
 pose proof (proj1 K) as Large.
 assert (Edge:16*4^Z.of_nat P<edgeAt P e) by (unfold edgeAt;lia).
 unfold mergeRange in C. cbv zeta in C.
 unfold rho,budgetAt,hb. destruct (N.ltb_spec (LpN (S P)) s) as [H|H].
 - unfold chargeAt in *. lia.
 - specialize (Lo ltac:(lia)). pose proof (low_two P s x e K Small S0 B ltac:(lia)). lia.
Qed.
End lin3e772_bounds.

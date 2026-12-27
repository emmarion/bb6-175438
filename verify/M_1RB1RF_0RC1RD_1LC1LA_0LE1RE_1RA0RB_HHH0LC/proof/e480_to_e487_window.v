(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String.
From L3 Require Import e115_to_e362_gate e26_to_e485_digits e27_to_e28_merge e485_to_e486_res e485_to_e497_words e487_to_e493_test e74_to_e196_spill
 e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
From L3 Require lin3e134_pat.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e480_prices.
Import String lin3e36_res lin3e35_hcr lin3e137_cnt lin3e83_law lin3e115_entry lin3e134_tok lin3e134_pat lin3e94_reg lin3e92_inv lin3e92_crossz.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma early_price ka i j :
 (6<=ka)%nat -> (2<=j<=3)%nat -> (i<=2*ka)%nat -> 0<=expZ i j ->
 capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J I E.
 assert (K0:(3<=ka)%nat) by lia.
 assert (T:2*Z.of_nat ka+35<=xiZ ka i j).
 { unfold xiZ,pK. pose proof (PZ _ K0). pose proof (pow4_lin ka).
   pose proof (lK_Z ka ltac:(lia)). lia. }
 assert (U:1<=uK ka) by (unfold uK;pose proof (pow4_lin ka);lia).
 pose proof (Z.pow_le_mono_r 2 _ _ ltac:(lia) T) as L.
 rewrite Z.pow_add_r,Z.pow_mul_r in L by lia.
 change ((2^2)^Z.of_nat ka) with (uK ka) in L.
 change (2^35) with 34359738368 in L.
 assert (C:0<cqK ka<=117*uK ka) by (unfold cqK;lia).
 assert (A:236640*cqK ka*1021^Z.of_nat (j-2)<2^xiZ ka i j).
 { assert (D:(j=2 \/ j=3)%nat) by lia. destruct D as [->| ->].
   - change (1021^Z.of_nat (2-2)) with 1. lia.
   - change (1021^Z.of_nat (3-2)) with 1021. lia. }
 split.
 - apply (proj2 (cross_Y ka K0 i j (proj1 J) E)).
   pose proof (proj2 (band_small ka K0 i j E) A).
   pose proof (Yq_pos ka K0 i j (proj1 J) E). lia.
 - unfold bandR. apply Z.leb_le. apply (proj1 (bandT_rem ka K0 i j (proj1 J) E)).
   apply (proj2 (bandT_small ka K0 i j (proj1 J) E)).
   unfold bB. apply Z.ltb_lt. exact A.
Qed.
End lin3e480_prices.

Module lin3e486_land.
Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e92_wok lin3e83_law lin3e92_crossz lin3e92_inv lin3e486_res lin3e486_accept lin3e480_prices.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma rem_amount3 ka i : (6<=ka)%nat -> (4<=i<=2*ka)%nat ->
 KR (PK ka)+6-3*remT ka i 3=tokJ ka i 3 /\ RangeZ (PK ka) (remT ka i 3).
Proof.
 intros K I. assert (H:(3<=ka)%nat) by lia.
 assert (E:expOK i 3) by (unfold expOK;lia).
 pose proof (tok_div3 ka H i 3 ltac:(lia) E).
 split;[lia|]. apply (rem_range ka H _ (tokJ ka i 3));[lia| |].
 - exact (proj1 (early_price ka i 3 K ltac:(lia) (proj2 I) E)).
 - exact (tok_ub ka H i 3 ltac:(lia) E).
Qed.
Local Open Scope nat_scope.
Theorem early_landing3 ka i :
 10<=ka -> 10<=i -> 2*i<=ka+10 ->
 LandP (PK ka) (Z.to_N (remT ka i 3)).
Proof.
 intros K I B. set (m:=i-5). set (d:=ka-2*m).
 assert (D:d+2*m=ka) by (unfold d,m;lia).
 pose proof (digit_match3 ka d m K ltac:(unfold m;lia) D) as R.
 cbv zeta in R. replace (m+5) with i in R by (unfold m;lia).
 pose proof (proj2 (rem_amount3 ka i ltac:(clear - K;lia) ltac:(clear - D I K d m;lia))) as T.
 assert (V:(0<=remT ka i 3)%Z) by (destruct T;(clear - H H0 I R d m;lia)).
 apply (Wok_land _ _ _ _ (prefix_accept3 ka d m K D)).
 - rewrite Z2N.id by exact V. exact R.
 - rewrite Z2N.id by exact V. exact T.
Qed.
Theorem landing_both3 ka i :
 10<=ka -> 10<=i<=2*ka ->
 LandP (PK ka) (Z.to_N (remT ka i 3)).
Proof.
 intros K [L U]. destruct (le_dec (2*i) (ka+10)) as [B|B].
 - exact (early_landing3 _ _ K L B).
 - assert (V:valOK ka i 3).
   { unfold valOK,hS. destruct (Nat.odd ka) eqn:O;[lia|].
     assert (A:Nat.even ka=true) by (unfold Nat.odd in O;destruct (Nat.even ka);[reflexivity|discriminate]).
     apply Nat.even_spec in A. destruct A. lia. }
   pose proof (proj1 (rem_amount3 ka i ltac:(lia) ltac:(lia))) as R.
   pose proof (proj1 (lin3e480_prices.early_price ka i 3 ltac:(lia) ltac:(lia) U
      ltac:(unfold lin3e134_tok.expZ;lia))) as C.
   exact (proj2 (land_tok ka ltac:(lia) i 3 _ ltac:(lia) V C R)).
Qed.
End lin3e486_land.

Module lin3e487_window.
Import lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_cst lin3e35_hcr lin3e92_wok lin3e28_merge lin3e486_accept lin3e486_res lin3e485_value
 lin3e92_inv lin3e487_word lin3e487_test.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma merge_residue ka d m :
 (10<=ka)%nat -> (5<=m)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+7)%nat in let i:=(m+5)%nat in let P:=PK ka in
 let M:=4^Z.of_nat (S (S h)) in
 Z.to_N ((12*Z.of_nat P+16+4*(remT ka i 3 mod mZ h)) mod M)=
 (4^N.of_nat (S (S h))-Tv (winX d m))%N.
Proof.
 intros K B D h i P M.
 pose proof (digit_match3 ka d m K B D) as R. cbv zeta in R. fold h i P in R.
 assert (E:M=4*mZ h) by (unfold M,mZ;rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia;reflexivity).
 pose proof (mZ_pos h).
 assert (L:length (winX d m)=S h) by (unfold winX,h;rewrite prefix_len3;cbn [length];lia).
 pose proof (proj1 (win_top _ _ _ L)) as U.
 pose proof (proj1 (win_values d m)) as W.
 assert (V:0<Z.of_N (Tv (winX d m))<M).
 { apply (f_equal Z.of_N) in W. rewrite !N2Z.inj_add,!N2Z.inj_mul in W.
   apply N2Z.inj_le in U. rewrite N2Z.inj_add,!radix in U.
   pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S h)) ltac:(clear - H P h i;lia) ltac:(clear - H P h i;lia)). unfold M. lia. }
 apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound;lia).
 rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite radix;lia). rewrite radix. fold M.
 rewrite R,E,<- (Z.mul_mod_distr_l _ _ 4) by (clear - H P h i;lia). rewrite Zplus_mod_idemp_r. rewrite <-E.
 pose proof (AP_K ka ltac:(clear - H K P h i;lia)) as A. fold P in A.
 pose proof (pow4_L P) as Y.
 assert (G:(M | 4^Z.of_nat (S P))).
 { unfold M. apply pow_div92. unfold P,PK,P0K,lK,h. pose proof (LpN_lin (ka-1)). clear - H H0 K P h i;lia. }
 destruct G as [q G]. apply (f_equal Z.of_N) in W.
 rewrite !N2Z.inj_add,!N2Z.inj_mul in W.
 change (Z.of_N (Tv (winX d m))=4*Z.of_N (Tv (digits3 d m))+28) in W.
 replace (12*Z.of_nat P+16+4*(AP P+1-Z.of_N (Tv (digits3 d m)))) with
   (M-Z.of_N (Tv (winX d m))+(8*q-1)*M) by (ring_simplify;lia).
 rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.
Theorem third_window ka i :
 (10<=ka)%nat -> (10<=i)%nat -> (2*i<=ka+10)%nat ->
 let h:=(ka+7)%nat in let P:=PK ka in
 mwin true P (ka+4) h (Z.to_N ((12*Z.of_nat P+16+4*(remT ka i 3 mod mZ h))
   mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros K I J h P. set (m:=(i-5)%nat). set (d:=(ka-2*m)%nat).
 assert (D:(d+2*m=ka)%nat) by (unfold d,m;lia).
 pose proof (merge_residue ka d m K ltac:(unfold m;lia) D) as R.
 cbv zeta in R. replace (m+5)%nat with i in R by (unfold m;(clear - I K P R d m;lia)). fold h P in R.
 rewrite R. exact (test3 ka d m K D).
Qed.
End lin3e487_window.

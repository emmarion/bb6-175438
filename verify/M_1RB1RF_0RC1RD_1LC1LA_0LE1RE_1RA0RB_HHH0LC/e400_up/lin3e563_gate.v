From L3 Require lin3e229_hit lin3e28_cert lin3e481_width lin3e482_checkwin lin3e508_dist lin3e511_scale lin3e514_deficit lin3e531_accept lin3e531_cert lin3e534_size lin3e555_age lin3e563_amount lin3e563_residue lin3e563_width lin3e563_words lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e508_dist lin3e511_scale lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e481_width lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e514_deficit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
From L3 Require Import lin3e534_size lin3e531_cert lin3e229_hit lin3e482_checkwin lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_origin.highAge hitY.
From L3 Require Import lin3e531_accept lin3e28_cert lin3e555_age lin3e563_width lin3e563_amount lin3e563_words lin3e563_residue lin3e93_sweep.
Local Open Scope Z_scope.
Lemma two_widths ka d j :
 (60<=ka)%nat -> (2<=d /\ j<=d)%nat ->
 exists t r w, fitPrice ka t r w /\ exists z,crossAge d j=w+z*mZ (ka+r-1).
Proof.
 intros K J. destruct (le_dec (ka+12) (spanT d)) as [B|B].
 - exists 12%nat,12%nat,0. split;[exact (fit_fixed _ K)|].
   destruct (proj2 (pair_shape d j)) as [v V].
   replace (spanT d) with ((ka+12)+(spanT d-(ka+12)))%nat in V by lia.
   rewrite quad_plus in V. exists (v*p4 (spanT d-(ka+12))).
   unfold mZ. replace (S (ka+12-1)) with (ka+12)%nat by lia.
   rewrite <-p4_eq,V. ring.
 - exists (spanT d-12)%nat,(arc d j),(crossAge d j). split;[apply fit_early;lia|].
   exists 0. ring.
Qed.
Theorem history_gate ka a j x :
 (60<=ka)%nat -> (j<=2+2*a)%nat ->
 let Y:=hitY (upstairs ka) (ageValue ka a j) (ageValue ka (S a) j) x in
 0<=Y -> exists h,winC (extent ka) h h 0 (Z.to_N Y mod 4^N.of_nat (S h))=true.
Proof.
 intros K Age Y X.
 destruct (two_widths ka (2+2*a) j K ltac:(lia)) as (t & r & w & B & Z0).
 set (h:=(ka+r-1)%nat). exists h.
 destruct (fitting_space ka t r w K B) as ((L & J & V & _) & G). fold h in L,J,V,G.
 destruct (fitting_amount ka t r w K B) as (y & E & A & U).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (ka+r)%nat by (unfold h;lia). exact U. }
 pose proof (mod_price _ _ _ X (bill_residue ka a j x h w _ K J Z0 E) ltac:(lia)) as R.
 destruct (fitting_words ka t r w y B E M) as (D & S0 & T & F & C).
 rewrite R.
 rewrite numeric_width.
 refine (fresh_prices (N.of_nat (extent ka)) h h y ltac:(clear - L;lia) L _ _ _ _ M D S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.

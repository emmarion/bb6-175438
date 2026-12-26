From L3 Require lin3e229_hit lin3e28_cert lin3e481_width lin3e482_checkwin lin3e508_bound lin3e508_dist lin3e514_deficit lin3e531_accept lin3e531_cert lin3e531_spans lin3e534_size lin3e555_age lin3e563_words lin3e596_width lin3e93_sweep lin3s7_blk.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e508_dist lin3e508_bound lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e481_width lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3s7_blk lin3e508_bound lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e514_deficit lin3e531_spans lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
From L3 Require Import lin3e534_size lin3e531_cert lin3e229_hit lin3e482_checkwin lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_origin.highAge hitY.
From L3 Require Import lin3e531_accept lin3e28_cert lin3e555_age lin3e563_words lin3e596_width lin3e93_sweep.
Local Open Scope Z_scope.
Lemma fixed_credit k y c :
 (6<=k)%nat -> origin c -> residue15 y (k+3) c ->
 okW (lowW y (k+12-1)).
Proof.
 intros K C X. replace (k+12-1)%nat with (k+3+9-1)%nat by lia.
 apply (upper_credit _ 9 (k+3) 9 c c);try assumption;try (exact (keep15 _ 9 (k+3) _ ltac:(lia) X)).
 all: try change (p4 9) with 262144.
 all: unfold origin in C;try lia;intros [v H];lia.
Qed.
Lemma charge_words ka t r w y :
 (6<=ka)%nat -> fitsCharge ka t r w ->
 15*Z.of_N y=(32285+87*w)+p4 ka*(160000+30*w) ->
 let h:=(ka+r-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 4=0)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros K [B|(_ & -> & ->)] E h M a U.
 - exact (fitting_words ka t r w y B E U).
 - change (15*Z.of_N y=32285+p4 ka*160000) in E.
   assert (H:residue15 (y+1) (ka+3) 32300).
   { exists 2500. rewrite N2Z.inj_add,quad_plus. change (p4 3) with 64. lia. }
   assert (M0:Z.of_N M=p4 ka*16777216).
   { unfold M. rewrite radix_Z. replace (S h) with (ka+12)%nat by (unfold h;lia).
     rewrite quad_plus. reflexivity. }
   assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
   { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
   assert (Y:residue15 a (ka+3) (-64600)).
   { exists (15*262144-5000). rewrite quad_plus. change (p4 3) with 64. lia. }
   assert (A:(4<=a)%N) by (pose proof (quad_pos ka);lia).
   split;[apply N2Z.inj;rewrite N2Z.inj_mod,N2Z.inj_add;change (Z.of_N 4) with 4;lia|].
   split;[apply N2Z.inj;rewrite N2Z.inj_mod;change (Z.of_N 4) with 4;lia|].
   split;[exact (fixed_credit _ _ _ K (or_introl eq_refl) H)|].
   split;[exact (fixed_credit _ _ _ K (or_intror (or_introl eq_refl)) Y)|].
   apply (fixed_credit _ _ (-64660) K (or_intror (or_intror eq_refl))).
   destruct Y as [v V]. exists v. rewrite N2Z.inj_sub by exact A. change (Z.of_N 4) with 4. lia.
Qed.
Theorem regular_child ka a j x :
 (6<=ka)%nat -> (j<=2+2*a)%nat ->
 let Y:=hitY (upstairs ka) (ageValue ka a j) (ageValue ka (S a) j) x in
 0<=Y -> exists h,winC (extent ka) h h 0 (Z.to_N Y mod 4^N.of_nat (S h))=true.
Proof.
 intros K Age Y X.
 destruct (regular_widths ka (2+2*a) j K ltac:(lia)) as (t & r & w & B & Z0).
 set (h:=(ka+r-1)%nat). exists h.
 destruct (charge_space ka t r w K B) as ((L & J & V & _) & G). fold h in L,J,V,G.
 destruct (charge_amount ka t r w K B) as (y & E & A & U).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (ka+r)%nat by (unfold h;lia). exact U. }
 pose proof (mod_price _ _ _ X (charge_residue ka a j x h w _ K J Z0 E) ltac:(lia)) as R.
 destruct (charge_words ka t r w y K B E M) as (D & S0 & T & F & C).
 rewrite R.
 rewrite numeric_width.
 refine (fresh_prices (N.of_nat (extent ka)) h h y ltac:(clear - L;lia) L _ _ _ _ M D S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.

(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import d40_to_r20_jumpc e26_to_e485_digits e30_to_e40_chk e38_to_e772_index e503_to_e537_digit e84_to_zq_form e92_to_e509_factor.
From L3 Require lin3e213_train.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e481_width.
Import lin3e35_kap lin3e35_hcr lin3e36_res lin3e216_room lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Definition child_size ka := 2*S (PK ka)+2.
Lemma radix_Z k : Z.of_N (4^N.of_nat k)=p4 k.
Proof.
 rewrite N2Z.inj_pow,p4_eq.
 replace (Z.of_N (N.of_nat k)) with (Z.of_nat k) by lia. reflexivity.
Qed.
Lemma size_eq ka : 3<=ka ->
 (3*(8*Z.of_nat (child_size ka)+7)=736*p4 ka-139)%Z.
Proof.
 intro K. pose proof (PZ ka K). pose proof (lK_Z ka ltac:(lia)).
 unfold child_size,PK. rewrite p4_eq. lia.
Qed.
Theorem min_width ka k : 3<=ka ->
 ((8*N.of_nat (child_size ka)+7<=4^N.of_nat k)%N <-> ka+4<=k).
Proof.
 intro K. pose proof (size_eq _ K) as S.
 pose proof (radix_Z k).
 assert (P:(64<=p4 ka)%Z).
 { rewrite p4_eq. change (4^3<=4^Z.of_nat ka)%Z. apply Z.pow_le_mono_r;lia. }
 split.
 - intros H0. destruct (le_dec (ka+4) k);[assumption|].
   pose proof (compare_p4 k (ka+3) ltac:(lia)) as U.
   replace (ka+3) with (Datatypes.S (Datatypes.S (Datatypes.S ka))) in U by lia.
   rewrite !lin3e213_train.fourS in U. lia.
 - intro L. pose proof (compare_p4 (ka+4) k L) as U.
   replace (ka+4) with (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S ka)))) in U by lia.
   rewrite !lin3e213_train.fourS in U. lia.
Qed.
End lin3e481_width.

Module lin3e512_spans.
Import lin3e503_price lin3e508_dist lin3s7_blk lin3r20_jumpc lin3e508_bound lin3e93_sweep lin3e510_credit lin3e510_spans.
Definition seed c := c=3200 \/ c= -6400 \/ c= -6580.
Lemma early y c : residue15 y 7 c -> seed c ->
 ((c=3200 /\ (y mod 16384=11136)%N) \/
  (c= -6400 /\ (y mod 16384=10496)%N) \/
  (c= -6580 /\ (y mod 16384=10484)%N)).
Proof.
 intros [z E] C. change (p4 7) with 16384 in E.
 pose proof (Z.mod_pos_bound (Z.of_N y) 16384 ltac:(lia)).
 destruct C as [->|[->| ->]];[left|right;left|right;right];split;try reflexivity;
 apply N2Z.inj;rewrite N2Z.inj_mod;
 change (Z.of_N 16384) with 16384;rewrite Z.mod_eq in * by lia;
 first [change (Z.of_N 11136) with 11136;lia|change (Z.of_N 10496) with 10496;lia|change (Z.of_N 10484) with 10484;lia].
Qed.
Lemma early_ok y c : residue15 y 7 c -> seed c -> solvent y 0 0 6.
Proof.
 intros E C. apply credit_ok. rewrite lowW_mod.
 change (4^N.of_nat 7)%N with 16384%N.
 destruct (early y c E C) as [[_ ->]|[[_ ->]|[_ ->]]];apply okb_ok;reflexivity.
Qed.
Theorem carry_credit y t ka r c a :
 (7<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 seed c -> residue15 y t c ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 okW (lowW y (ka+r-1)).
Proof.
 intros K T B C X A L U Y. unfold seed in C. apply credit_ok. intros i I.
 destruct (le_dec i 6) as [D|D].
 { exact (early_ok y c (keep15 _ 7 t _ ltac:(lia) X) C i D). }
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(7<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 7 e ltac:(lia)) as R. change (p4 7) with 16384 in R.
   apply (large_step y i e c);try lia.
   - destruct (le_dec (S i) t).
     + unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(lia));lia.
     + unfold e. rewrite Nat.min_r by lia. lia.
   - exact (keep15 _ e t _ ltac:(lia) X).
   - intros [v V]. lia. }
 set (e:=Nat.min (S i) ka).
 assert (E:(r<=e /\ e<=S i /\ e<=ka /\ S i<=2*e)%nat) by (unfold e;lia).
 pose proof (quad_le r e ltac:(lia)).
 pose proof (scale_bound e ltac:(lia)).
 apply (large_step y i e a);try assumption;try lia.
 exact (keep15 _ e ka _ ltac:(lia) Y).
Qed.
End lin3e512_spans.

Module lin3e531_accept.
Import lin3e9_inv lin3e481_width lin3e93_sweep.
Local Opaque lin3e38_k2.kap2K.
Lemma mod_price x y h :
 0<=x -> x mod mZ h=Z.of_N y mod mZ h ->
 (y<4^N.of_nat (S h))%N ->
 (Z.to_N x mod 4^N.of_nat (S h)=y)%N.
Proof.
 intros X E B. apply N2Z.inj. rewrite N2Z.inj_mod,Z2N.id by exact X.
 rewrite <- (N.mod_small _ _ B) at 1.
 rewrite N2Z.inj_mod,radix_Z,p4_eq. exact E.
Qed.
End lin3e531_accept.

Module lin3e557_words.
Import lin3e35_kap lin3e508_dist lin3e35_hcr lin3e481_width lin3s7_blk lin3e508_bound lin3e512_spans lin3e93_sweep.
Local Opaque lin3e38_k2.kap2K.
Definition fixedHit ka := (1279+3200*lK ka)%N.
Definition fixedWidth ka := (ka+7-1)%nat.
Lemma fixed_amount ka :
 (6<=ka)%nat -> 15*Z.of_N (fixedHit ka)=3185+p4 ka*16000.
Proof.
 intro K. pose proof (lK_Z ka ltac:(lia)) as E. rewrite <-p4_eq in E.
 unfold fixedHit. rewrite N2Z.inj_add,N2Z.inj_mul.
 change (Z.of_N 1279) with 1279. change (Z.of_N 3200) with 3200. lia.
Qed.
Lemma fixed_words ka :
 (6<=ka)%nat ->
 let y:=fixedHit ka in let h:=fixedWidth ka in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N /\ ((y+1) mod 4=0)%N /\ (a mod 1024=256)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-12) h).
Proof.
 intro K0. destruct (Nat.eq_dec ka 6) as [->|N6]; [clear;vm_compute;repeat split;(reflexivity||discriminate||lia||idtac)|]. assert (K:(6<ka)%nat) by lia. intros y h M a. 
 pose proof (fixed_amount _ K0)  as E. fold y in E.
 assert (M0:Z.of_N M=p4 ka*16384).
 { unfold M. rewrite radix_Z. replace (S h) with (ka+7)%nat by (unfold h,fixedWidth;lia).
   rewrite quad_plus. reflexivity. }
 assert (U:(8*y<M)%N).
 { pose proof (quad_pos ka). apply N2Z.inj_lt. rewrite N2Z.inj_mul. change (Z.of_N 8) with 8. lia. }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (X:residue15 (y+1) ka 3200) by (exists 16000;rewrite N2Z.inj_add;lia).
 assert (Y:residue15 a ka (-6400)) by (exists (15*16384-32000);lia).
 assert (R:((y+1) mod 4=0)%N).
 { destruct (early _ _ (keep15 _ 7 ka _ K X) (or_introl eq_refl)) as [[_ W]|[[V _]|[V _]]];try discriminate.
   pose proof (N.div_mod (y+1) 16384 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (4096*((y+1)/16384)+2784));lia. }
 assert (A:(a mod 1024=256)%N).
 { destruct (early _ _ (keep15 _ 7 ka _ K Y) (or_intror (or_introl eq_refl))) as [[V _]|[[_ W]|[V _]]];try discriminate.
   pose proof (N.div_mod a 16384 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (16*(a/16384)+10));lia. }
 assert (B:(12<=a)%N) by (pose proof (N.div_mod a 1024 ltac:(clear;lia));(clear - A AU E H M M0 R U a h y;lia)).
 assert (Z0:residue15 (a-12) ka (-6580)).
 { exists (15*16384-32000). rewrite N2Z.inj_sub by exact B. change (Z.of_N 12) with 12. lia. }
 refine (conj U (conj R (conj A _))). unfold h,fixedWidth.
 assert (C:forall t c,seed c -> -6580<=c<=3200 -> ~(15|c) -> residue15 t ka c ->
    okW (lowW t (ka+7-1))).
 { intros t c S0 L F J. apply (carry_credit _ 7 ka 7 c c);try assumption;try (change (p4 7) with 16384;lia).
   exact (keep15 _ 7 ka _ K J). }
 split;[apply (C _ 3200)|split;[apply (C _ (-6400))|apply (C _ (-6580))]];
   try assumption;unfold seed;try lia;intros [v V];(clear - A AU B E M M0 R U V a h y;lia).
Qed.
End lin3e557_words.

Module lin3e575_credit.
Import lin3e503_price lin3e508_dist lin3s7_blk lin3r20_jumpc lin3e508_bound lin3e93_sweep lin3e510_credit lin3e510_spans.
Definition origin4 c := c=323360 \/ c= -646600 \/ c= -646660.
Lemma initial4 y c : residue15 y 11 c -> origin4 c ->
 ((c=323360 /\ (y mod 4194304=2817760)%N) \/
  (c= -646600 /\ (y mod 4194304=2753096)%N) \/
  (c= -646660 /\ (y mod 4194304=2753092)%N)).
Proof.
 intros [z E] C. change (p4 11) with 4194304 in E.
 pose proof (Z.mod_pos_bound (Z.of_N y) 4194304 ltac:(lia)).
 destruct C as [->|[->| ->]];[left|right;left|right;right];split;try reflexivity;
 apply N2Z.inj;rewrite N2Z.inj_mod;
 change (Z.of_N 4194304) with 4194304;rewrite Z.mod_eq in * by lia;
 first [change (Z.of_N 2817760) with 2817760;lia|change (Z.of_N 2753096) with 2753096;lia|change (Z.of_N 2753092) with 2753092;lia].
Qed.
Lemma initial4_ok y c : residue15 y 11 c -> origin4 c -> solvent y 0 0 10.
Proof.
 intros E C. apply credit_ok. rewrite lowW_mod.
 change (4^N.of_nat 11)%N with 4194304%N.
 destruct (initial4 y c E C) as [[_ ->]|[[_ ->]|[_ ->]]];apply okb_ok;reflexivity.
Qed.
Theorem credit4 y t ka r c a :
 (11<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 origin4 c -> residue15 y t c ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 okW (lowW y (ka+r-1)).
Proof.
 intros K T B C X A L U Y. unfold origin4 in C. apply credit_ok. intros i I.
 destruct (le_dec i 10) as [D|D].
 { exact (initial4_ok y c (keep15 _ 11 t _ ltac:(lia) X) C i D). }
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(11<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 11 e ltac:(lia)) as R. change (p4 11) with 4194304 in R.
   apply (large_step y i e c);try lia.
   - destruct (le_dec (S i) t).
     + unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(lia));lia.
     + unfold e. rewrite Nat.min_r by lia. lia.
   - exact (keep15 _ e t _ ltac:(lia) X).
   - intros [v V]. lia. }
 set (e:=Nat.min (S i) ka).
 assert (E:(r<=e /\ e<=S i /\ e<=ka /\ S i<=2*e)%nat) by (unfold e;lia).
 pose proof (quad_le r e ltac:(lia)).
 pose proof (scale_bound e ltac:(lia)).
 apply (large_step y i e a);try assumption;try lia.
 exact (keep15 _ e ka _ ltac:(lia) Y).
Qed.
End lin3e575_credit.

Module lin3e597_fixed.
Import lin3e508_dist lin3e481_width lin3s7_blk lin3e508_bound Znumtheory lin3e575_credit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Lemma regular_frozen_words k y :
 (6<=k)%nat -> 15*Z.of_N y=323285+p4 k*1600000 ->
 let h:=(k+15-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 64=28)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intro K0. destruct (Nat.eq_dec k 6) as [->|N6];[intro E;change (p4 6) with 4096 in E;assert (E1:y=436928219%N) by lia;clear -E1;subst y;vm_compute;intros _;repeat split;(reflexivity||discriminate||lia||idtac)|]. assert (K:(6<k)%nat) by lia. intros E h M a U.
 assert (J:residue15 (y+5)  (k+4) 323360).
 { exists 6250. rewrite N2Z.inj_add,quad_plus. change (p4 4) with 256. lia. }
 assert (R:((y+1) mod 64=28)%N).
 { destruct (initial4 _ _ (keep15 _ 11 (k+4) _ ltac:(lia) J) (or_introl eq_refl)) as [[_ W]|[[X _]|[X _]]];try discriminate.
   pose proof (N.div_mod (y+5) 4194304 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (65536*((y+5)/4194304)+44027));lia. }
 assert (M0:Z.of_N M=p4 k*1073741824).
 { unfold M. rewrite radix_Z. replace (S h) with (k+15)%nat by (unfold h;lia).
   rewrite quad_plus. reflexivity. }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (Y:residue15 a (k+4) (-646600)).
 { exists (15*4194304-12500). rewrite quad_plus. change (p4 4) with 256. lia. }
 assert (C:forall z c,origin4 c -> residue15 z (k+4) c -> okW (lowW z h)).
 { intros z c V D. unfold h. replace (k+15)%nat with (k+4+11)%nat by lia.
   refine (credit4 z 11 (k+4) 11 c c ltac:(lia) (le_n _) _ V (keep15 z 11 (k+4) c ltac:(lia) D) _ _ _ D).
   - change (p4 11) with 4194304. lia.
   - intros [v F]. unfold origin4 in V. lia.
   - change (p4 11) with 4194304. unfold origin4 in V;lia.
   - change (p4 11) with 4194304. unfold origin4 in V;lia. }
 assert (A:(a mod 4=0 /\ 4<=a)%N).
 { destruct (initial4 _ _ (keep15 _ 11 (k+4) _ ltac:(lia) Y) (or_intror (or_introl eq_refl))) as [[X0 _]|[[_ W]|[X0 _]]];try discriminate.
   pose proof (N.div_mod a 4194304 ltac:(lia)). split;[|lia]. symmetry;apply (N.mod_unique _ _ (1048576*(a/4194304)+688274));lia. }
 split;[exact R|]. destruct A as [A B]. split;[exact A|]. split.
 - exact (C _ 323360 (or_introl eq_refl) J).
 - split;[exact (C _ (-646600) (or_intror (or_introl eq_refl)) Y)|].
   apply (C _ (-646660) (or_intror (or_intror eq_refl))).
   destruct Y as [v V]. exists v. rewrite N2Z.inj_sub by exact B. change (Z.of_N 4) with 4. lia.
Qed.
End lin3e597_fixed.

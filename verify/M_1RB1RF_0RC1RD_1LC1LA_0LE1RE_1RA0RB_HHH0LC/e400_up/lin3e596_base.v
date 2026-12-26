From L3 Require lin3e259_index.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_l3 lin3e223_place lin3e237_amount lin3e238_small lin3e238_formula lin3e238_range lin3e238_capacity lin3e504_hist lin3e504_age lin3e504_band lin3e516_origin lin3e546_order lin3e546_band lin3e546_gate lin3e547_product lin3e549_normal lin3e549_second lin3e550_scale lin3e553_scan lin3e554_source lin3e554_factor.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K lam3 kap3K aged due budget3.
Theorem exact_initial k :
 (6<=k)%nat -> initialUpper k=budget3 k (anchor k 2).
Proof.
 intro K. unfold initialUpper. apply recover_price.
 unfold regularPrice. change (lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
 rewrite triple_factor by lia. unfold basePrice,startMass,anchor.
 rewrite factor3,aged_mass. pose proof (due_mass k 2 0 K) as D.
 rewrite Nat.add_0_r in D. rewrite D.
 change (Z.of_nat (2-1)) with 1. change (Z.of_nat 2) with 2. ring.
Qed.
Lemma root_bound k Q j :
 (6<=k)%nat -> (j<=Q)%nat -> (Q<=811)%nat -> (2*j<=811)%nat ->
 old k (S Q) j<=M2K k.
Proof.
 intros K J H B. set (n:=Nat.max Q (2*j)).
 assert (A:fitsLast k n (lin3e259_index.markerAt 2 n)) by
   exact (proj1 (limit_iff _ _ K) (safe_small k n K ltac:(unfold n;lia))).
 assert (E:(j<=lin3e259_index.markerAt 2 n<=n)%nat).
 { unfold lin3e259_index.markerAt. pose proof (Nat.div_mod (n+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (n+1) 2 ltac:(lia)). unfold n in *. lia. }
 assert (V:old k (S Q) j<=old k (S n) j).
 { assert (Q<=n)%nat by (unfold n;lia). clear A E. clearbody n. induction H0 as [|q H0 IH];[lia|].
   exact (Z.le_trans _ _ _ IH (later_index k (S q) j K ltac:(lia))). }
 eapply Z.le_trans;[exact V|]. eapply Z.le_trans;[exact (older_index k (S n) j (lin3e259_index.markerAt 2 n) K ltac:(lia))|exact A].
Qed.
Lemma small_anchor ka : (6<=ka)%nat -> tiny3 ka (anchor ka 2).
Proof.
 intro K. set (d:=2%nat).
 set (j:=(d-1)%nat). set (u:=anchor ka d).
 pose proof (aged_band ka d j ltac:(lia) ltac:(unfold j,d;lia)) as (L & _ & V).
 unfold lo2K in L. unfold u,anchor. fold j.
 pose proof (kap_positive ka ltac:(lia)) as C.
 assert (B:aged ka (11+j) (due ka d)<=M2K ka) by
   exact (root_bound ka 14 12 K ltac:(lia) ltac:(lia) ltac:(lia)).
 split;[lia|]. split;[exact C|].
 apply (room_tiny lam2 _ (aged ka j (due ka d)) _ (M2K ka) eq_refl ltac:(lia) C).
 - unfold M2K. change ((4^Z.of_nat (upperP ka)-(12*Z.of_nat (upperP ka)+16))/4<=4^Z.of_nat (upperP ka)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP ka)) ltac:(lia)). lia.
 - assert (Y:vL lam2 (kap2K ka) (aged ka (11+j) (due ka d))<=vL lam2 (kap2K ka) (M2K ka))
      by (unfold vL,lam2;lia).
   eapply Z.le_trans;[|exact Y]. rewrite !aged_mass,Nat2Z.inj_add,Z.pow_add_r by lia.
   rewrite <-Z.mul_assoc. rewrite <-aged_mass.
   apply Z.mul_le_mono_nonneg_r;[exact V|apply Z.lt_le_incl;reflexivity].
Qed.
Theorem initial_band ka : (6<=ka)%nat ->
 lo3K ka<=initialUpper ka<=M3K ka /\ 0<=vL lam3 (kap3K ka) (initialUpper ka).
Proof.
 intro K. rewrite exact_initial by exact K.
 exact (third_range ka _ ltac:(lia) (small_anchor ka K)).
Qed.

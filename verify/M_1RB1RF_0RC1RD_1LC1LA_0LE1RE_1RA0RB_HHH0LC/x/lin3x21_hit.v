From L3 Require lin3e229_hit lin3e27_geo lin3e28_cert lin3e35_kap lin3e39_inst lin3e481_width lin3e482_checkwin lin3e514_deficit lin3e531_accept lin3e531_cert lin3e534_size lin3e596_child lin3e596_width lin3e83_law lin3e92_crossz lin3h32_line lin3h32_rows lin3x17_hit.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e83_law lin3e92_crossz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e481_width.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e514_deficit lin3e92_crossz lin3e83_law.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
From L3 Require Import lin3e534_size lin3e531_cert lin3e229_hit lin3e482_checkwin.
Local Open Scope Z_scope.
Local Opaque lin3e522_origin.highAge hitY.
From L3 Require Import lin3e531_accept lin3e28_cert lin3e596_width.
Local Open Scope Z_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e39_inst lin3e514_deficit lin3e596_child lin3x17_hit.
Local Notation W2 := lin3h32_rows.W2.
Local Notation cfL := lin3h32_line.cfL.
Theorem hitU ka u k :
 (6<=ka)%nat -> (3*k<=2*u+2)%nat ->
 exists h, forall b c x,
 vL lam3 (kap3K ka) b=cfL lam3 u k*W2 ka -> vL lam3 (kap3K ka) c=cfL lam3 (S u) k*W2 ka ->
 let Y:=hitY (upstairs ka) b c x in
 0<=Y -> winC (extent ka) h h 0 (Z.to_N Y mod 4^N.of_nat (S h))=true.
Proof.
 intros K Age. set (a:=(u-k)%nat).
 destruct (widthsO ka (2+2*a) k K ltac:(unfold a;lia)) as (t & r & w & B & Z0).
 set (h:=(ka+r-1)%nat). exists h. intros b c x Mb Mc Y X.
 replace u with (a+k)%nat in Mb by (unfold a;lia). replace (S u) with (S a+k)%nat in Mc by (unfold a;lia).
 destruct (charge_space ka t r w K B) as ((L & J & V & _) & G). fold h in L,J,V,G.
 destruct (charge_amount ka t r w K B) as (y & E & A & U).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (ka+r)%nat by (unfold h;lia). exact U. }
 assert (J2:(2*S (h+2)<=P0K ka)%nat).
 { assert (R:(12<=r<=36*ka)%nat) by (destruct B as [((J0 & U0 & R) & _)|(_ & -> & _)];lia).
   pose proof (pK_big ka ltac:(lia)). unfold h,pK in *. lia. }
 pose proof (mod_price _ _ _ X (residue_hit ka a k b c x h w _ K J2 Mb Mc Z0 E) ltac:(lia)) as R.
 destruct (charge_words ka t r w y K B E M) as (D & S0 & T & F & C).
 rewrite R.
 rewrite numeric_width.
 refine (fresh_prices (N.of_nat (extent ka)) h h y ltac:(clear - L;lia) L _ _ _ _ M D S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
Definition hitCert (ka u k h:nat) : Prop := forall b c x,
 vL lam3 (kap3K ka) b=cfL lam3 u k*W2 ka -> vL lam3 (kap3K ka) c=cfL lam3 (S u) k*W2 ka ->
 0<=hitY (upstairs ka) b c x -> winC (extent ka) h h 0 (Z.to_N (hitY (upstairs ka) b c x) mod 4^N.of_nat (S h))=true.
Theorem hit_cert ka u k : (6<=ka)%nat -> (3*k<=2*u+2)%nat -> exists h, hitCert ka u k h.
Proof. exact (hitU ka u k). Qed.

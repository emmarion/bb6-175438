From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e223_place lin3e302_pure lin3e547_product lin3e549_second lin3e549_curve lin3h15_base lin3h68_root.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition basePriceL (b:Line) ka := factor (upperP ka) lam2*(muL lam2*(lam2^2*startMassL b ka)).
Lemma base_scale b ka : (6<=ka)%nat -> basePrice ka=seedFactor b*basePriceL b ka.
Proof.
 intro K. unfold basePrice,basePriceL. generalize (mass_scale b ka K).
 generalize (startMass ka) (startMassL b ka). intros s t E. rewrite E. ring.
Qed.
Lemma base_positiveL b ka : (6<=ka)%nat -> 0<basePriceL b ka.
Proof.
 intro K. pose proof (base_positive ka K) as P. rewrite (base_scale b ka K) in P.
 pose proof (factor_range b). nia.
Qed.
Local Opaque Z.pow.

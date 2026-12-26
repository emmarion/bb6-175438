From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_relay lin3e228_free lin3e229_last lin3e236_fresh lin3e237_amount lin3e238_range lin3e92_inv lin3e83_law lin3e92_crossz lin3e224_class lin3e40_l3 lin3e41_fin.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cancel_digit j n x :
 (2^(16*Z.of_nat n)*mZ j | lam2^Z.of_nat n*x) -> (mZ j | x).
Proof.
 intro H.
 apply (Gauss _ (1042441^Z.of_nat n)).
 2:{ apply rel_prime_Zpower_r;[lia|]. unfold mZ. apply rel_prime_sym.
   apply rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity. }
 - destruct H as (z & H). exists z.
   change lam2 with (2^16*1042441) in H.
   rewrite Z.pow_mul_l,<-Z.pow_mul_r in H by lia.
   apply (Z.mul_reg_l _ _ (2^(16*Z.of_nat n)));[apply Z.pow_nonzero;lia|].
   rewrite !Z.mul_assoc. rewrite H. ring.
Qed.
Lemma deep_class ka i t rs y j :
 (3<=ka)%nat -> rs<>[] -> Aligned ka i t (freshL rs y) ->
 16*Z.of_nat (length rs)+2*Z.of_nat j+2<=4*Z.of_nat i-6-8*Z.of_nat t ->
 (mZ j | vL lam2 (kap2K ka) (last rs 0)).
Proof.
 intros K R (((_ & _ & G & _) & _) & _ & _ & F) H.
 destruct rs as [|h tl];[contradiction|].
 change (GeoL lam2 (kap2K ka) (h::tl)) in G.
 change (balanceAt ka i t=lam2*h+kap2K ka) in F.
 apply (cancel_digit j (length (h::tl))).
 cbn [length] in H |- *.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 rewrite <-Z.mul_assoc,(geo_last _ _ _ _ G).
 rewrite (Z.mul_comm (muL lam2^Z.of_nat (length tl)) (vL lam2 (kap2K ka) h)), (Z.mul_assoc lam2), (Z.mul_comm _ (muL lam2^Z.of_nat (length tl))),<- (proj1 (vL_aff lam2 ltac:(unfold lam2;lia) _ _ _) F).
 apply Z.divide_mul_r. unfold balanceAt. rewrite factor_balance.
 rewrite (vv_tok ka K) by (unfold expOK;lia).
 apply Z.divide_mul_r. apply Z.divide_mul_l. apply Z.divide_mul_r.
 unfold Yq. rewrite p2_pow. apply Z.divide_mul_r.
 rewrite mZ_2,<-Z.pow_add_r by lia.
 match goal with |- (2^?a | 2^?b) => exists (2^(b-a)); rewrite <- Z.pow_add_r by lia; f_equal;lia end.
Qed.
Lemma third_class ka u : (3<=ka)%nat ->
 (mZ (ka+7) | vL lam2 (kap2K ka) u) ->
 budget3 ka u mod mZ (ka+7)=c3h ka.
Proof.
 intros K H.
 pose proof (hres3_c ka (ka+7)%nat K ltac:(pose proof (Hj9 _ K);lia)) as E.
 pose proof (mZ_pos (ka+7)) as M.
 apply Z.mod_divide in E;[|lia]. unfold c3h.
 apply div_mod_eq;[exact M| |unfold c3K;apply Z.mod_mod;lia].
 apply (Gauss _ (lam3-1)).
 2:{ unfold mZ. apply rel_prime_sym. apply rel_prime_Zpower_r;[lia|].
   apply Zgcd_1_rel_prime. reflexivity. }
 - replace ((lam3-1)*(budget3 ka u-c3K ka (ka+7))) with
    (vL lam3 (kap3K ka) (budget3 ka u)-(kap3K ka+(lam3-1)*c3K ka (ka+7)))
      by (unfold vL;generalize (kap3K ka),(budget3 ka u),(c3K ka (ka+7)),lam3;intros;ring).
   apply Z.divide_sub_r;[|exact E]. rewrite (triple_factor ka u K).
   apply Z.divide_mul_r. exact H.
Qed.

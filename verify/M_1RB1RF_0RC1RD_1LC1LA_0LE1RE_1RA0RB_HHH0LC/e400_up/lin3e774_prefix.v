From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r14_win lin3r20_jumpc lin3s7_blk lin3e19_can lin3e22_climb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Slope.
Variables p k0 jw t0 : nat.
Variable x : N.
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= jw)%nat.
Hypothesis Hp : (2 * k0 + jw <= p)%nat.
Hypothesis Hsz : 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0.
Hypothesis Hx4 : x mod 4 = 0.
Hypothesis Hdj : (x / p4 jw) mod 4 <> 3.
Hypothesis Hwj : okW (lowW (p4 t0 * x) (jw + t0)).
Definition PrefixStage (t n M : nat) (T m : N) :=
 (t+n=p)%nat /\ M=(S p+t)%nat /\ 1<=m /\
 T + p4 (S (S n))*m = p4 t*x + 2*p4 (S n) /\
 T<p4 (S M).
Lemma prefix_tail t n M T m : PrefixStage t n M T m ->
 exists u, T + u*p4 (S n)=p4 t*x.
Proof.
 intros (_ & _ & Hm & ET & _). exists (4*m-2). rewrite pow4_S in ET. rewrite N.mul_sub_distr_r.
 replace (4*m*p4 (S n)) with (4*p4 (S n)*m) by ring. pose proof (N.mul_le_mono_l _ _ (p4 (S n)) Hm). lia.
Qed.
Lemma prefix_mod4 t n M T m : PrefixStage t n M T m -> T mod 4=0.
Proof.
 intro HS. destruct (prefix_tail _ _ _ _ _ HS) as [u E].
 rewrite pow4_S in E.
 replace (u*(4*p4 n)) with (u*p4 n*4) in E by ring.
 rewrite <-(N.Div0.mod_add T (u*p4 n) 4),E,N.Div0.mul_mod,Hx4,N.mul_0_r. reflexivity.
Qed.
Lemma prefix_D t n M T m : PrefixStage t n M T m ->
 (k0<=t)%nat -> (k0<=n)%nat -> okW (lowW T M).
Proof.
 intros HS Ht Hn. destruct (prefix_tail _ _ _ _ _ HS) as [u E].
 destruct HS as (Hs & HM & _).
 assert (Hd:N.divide (p4 (S k0)) T).
 { destruct (p4_div k0 t Ht) as [a A]. destruct (p4_div (S k0) (S n) ltac:(lia)) as [b B].
   pose proof (N.div_mod x 4 ltac:(clear;lia)) as D. rewrite Hx4,N.add_0_r in D.
   rewrite A,B,D,pow4_S in E. exists (a*(x/4)-u*b).
   rewrite pow4_S. rewrite N.mul_sub_distr_r.
   replace (a*(x/4)*(4*p4 k0)) with (a*p4 k0*(4*(x/4))) by ring.
   replace (u*b*(4*p4 k0)) with (u*(b*(4*p4 k0))) by ring. lia. }
  apply (okW_low T M k0 Hk0 ltac:(lia)).
  - rewrite (digit_D T k0 Hd). lia.
  - rewrite (lowW_D T k0 Hd). apply okW_repD.
  - subst M. pose proof Hsz. assert (N.of_nat (S p + t) <= N.of_nat (2 * p + 1)) by lia. lia.
Qed.
Lemma prefix_W t n M T m : PrefixStage t n M T m -> (t0<=t)%nat -> (t<k0)%nat ->
 okW (lowW T M).
Proof.
 intros HS Ht0 Ht. destruct (prefix_tail _ _ _ _ _ HS) as [u E].
 destruct HS as (Hs & HM & _).
 destruct (p4_div (S (jw+t)) (S n) ltac:(clear -Hp Hs Ht;lia)) as [a A].
 assert (Eq:T mod p4 (S (jw+t))=(p4 t*x) mod p4 (S (jw+t))).
 { rewrite <-E,A,N.mul_assoc,N.Div0.mod_add. reflexivity. }
 change (T mod 4^N.of_nat (S (jw+t))=(p4 t*x) mod 4^N.of_nat (S (jw+t))) in Eq.
 apply (okW_low T M (jw+t) ltac:(clear -Hkj Hk0;lia) ltac:(clear -HM Hp;lia)).
 - rewrite <- (digit_mod T (jw+t) (S (jw+t)) ltac:(clear;lia)),Eq,digit_mod by (clear;lia).
   change ((p4 t*x/p4 (jw+t)) mod 4 <> 3).
   replace (jw+t)%nat with (t+jw)%nat by (clear;lia). rewrite p4_add.
   rewrite N.Div0.div_mul_cancel_l by (pose proof (p4_pos t);lia). exact Hdj.
 - rewrite lin3r20_jumpc.lowW_mod,Eq,<-lin3r20_jumpc.lowW_mod.
    assert (Ea : (p4 t0 * x) mod 4 = 0) by (rewrite N.Div0.mul_mod, Hx4, N.mul_0_r; reflexivity).
    replace (p4 t * x) with (p4 (t - t0) * (p4 t0 * x))
      by (rewrite N.mul_assoc, <- p4_add; replace (t-t0+t0)%nat with t by (clear -Ht0;lia); reflexivity).
    replace (jw + t)%nat with ((jw + t0) + (t - t0))%nat by (clear -Ht0;lia).
    rewrite (lowW_shift (p4 t0 * x) (jw + t0) (t - t0) Ea). apply okW_snocD; [apply NF_lowW | exact Hwj].
  - subst M. clear -Hsz Hs Hkj. pose proof Hsz. pose proof Hkj. assert (L0:(k0<=jw+t)%nat) by lia. assert (D:p4 k0<=p4 (jw+t)) by (apply N.pow_le_mono_r;lia).
    assert (N.of_nat (S p + t) <= N.of_nat (2 * p + 1)) by lia. lia.
Qed.
End Slope.

From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3r14_win lin3r20_jumpc lin3s7_blk lin3e19_can lin3e22_climb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e449_stage.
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
Definition BorrowStage (t n M : nat) (T m : N) :=
 (t+n=p)%nat /\ M=(S p+t)%nat /\ 1<=m /\
 T + p4 (S (S n))*m = p4 t*x + 2*p4 (S n) /\
 8*p4 n<=15*T /\ T<p4 (S M).
Lemma borrow_next t n M T m : BorrowStage t (S n) M T m ->
 2*p4 (S n)<=4*T /\ BorrowStage (S t) n (S M) (4*T-2*p4 (S n)) (16*m-7).
Proof.
 intros (Hs & HM & Hm & ET & L & U).
 pose proof (p4_pos n) as Q.
 unfold BorrowStage. repeat rewrite pow4_S in ET. rewrite pow4_S in L. rewrite pow4_S in U. repeat rewrite pow4_S.
 rewrite N.mul_sub_distr_l.
 replace (4*(4*p4 n)*(16*m)) with (256*(p4 n*m)) by ring.
 replace (4*(4*p4 n)*7) with (112*p4 n) by ring.
 replace (4*(4*(4*p4 n))*m) with (64*(p4 n*m)) in ET by ring.
 replace (4*p4 t*x) with (4*(p4 t*x)) by ring.
 pose proof (N.mul_le_mono_l _ _ (p4 n) Hm). repeat split;lia.
Qed.
Lemma borrow_tail t n M T m : BorrowStage t n M T m ->
 exists u, T + u*p4 (S n)=p4 t*x.
Proof.
 intros (_ & _ & Hm & ET & _). exists (4*m-2). rewrite pow4_S in ET. rewrite N.mul_sub_distr_r.
 replace (4*m*p4 (S n)) with (4*p4 (S n)*m) by ring. pose proof (N.mul_le_mono_l _ _ (p4 (S n)) Hm). lia.
Qed.
Lemma borrow_mod4 t n M T m : BorrowStage t n M T m -> T mod 4=0.
Proof.
 intro HS. destruct (borrow_tail _ _ _ _ _ HS) as [u E].
 rewrite pow4_S in E.
 replace (u*(4*p4 n)) with (u*p4 n*4) in E by ring.
 rewrite <-(N.Div0.mod_add T (u*p4 n) 4),E,N.Div0.mul_mod,Hx4,N.mul_0_r. reflexivity.
Qed.
Lemma borrow_D t n M T m : BorrowStage t n M T m ->
 (k0<=t)%nat -> (k0<=n)%nat -> okW (lowW T M).
Proof.
 intros HS Ht Hn. destruct (borrow_tail _ _ _ _ _ HS) as [u E].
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
Lemma borrow_W t n M T m : BorrowStage t n M T m -> (t0<=t)%nat -> (t<k0)%nat ->
 okW (lowW T M).
Proof.
 intros HS Ht0 Ht. destruct (borrow_tail _ _ _ _ _ HS) as [u E].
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
Lemma borrow_word t n M T m : BorrowStage t n M T m -> (n<t)%nat ->
 exists u,NF u /\ lowW T M=u++[pB]++repeat pD n /\ Tv (u++[pB]++repeat pD n)=T.
Proof.
 intros (Hs & HM & Hm & E & L & U) J.
 destruct (p4_div (S n) t J) as [a A].
 pose proof (N.div_mod x 4 ltac:(lia)) as D. rewrite Hx4,N.add_0_r in D.
 rewrite A,D,(pow4_S (S n)) in E.
 assert (B:WideStage p 0 t n M T (a*(x/4)-m)).
 { unfold WideStage. rewrite N.mul_0_r,N.mul_sub_distr_l. repeat rewrite pow4_S.
   repeat rewrite pow4_S in E. rewrite pow4_S in U. pose proof (p4_pos n).
   replace (a*(4*p4 n)*(4*(x/4))) with (4*(4*p4 n)*(a*(x/4))) in E by ring.
   assert (B:4*(4*p4 n)*m<=4*(4*p4 n)*(a*(x/4))).
   { destruct (N.le_gt_cases m (a*(x/4))) as [G|G];[apply N.mul_le_mono_l;exact G|].
     assert (G1:a*(x/4)+1<=m) by lia.
     apply (N.mul_le_mono_l _ _ (4*(4*p4 n))) in G1.
     rewrite N.mul_add_distr_l in G1. lia. }
   repeat split;lia. }
 assert (Z0:(0/p4 jw) mod 4<>3).
 { rewrite N.div_0_l by (pose proof (p4_pos jw);lia). discriminate. }
 exact (wide_word p k0 jw 0 Hk0 Hkj Hp Hsz eq_refl Z0 _ _ _ _ _ B J).
Qed.
Lemma borrow_WD d : forall n t M T m, (n = k0 + d)%nat -> (t0 <= t)%nat -> BorrowStage t n M T m ->
  CL n M T /\ exists u, NF u /\ ZF n M T = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof.
  induction d as [|d IH]; intros n t M T m En Ht0 HS.
  -
    assert (Hnt : (n < t)%nat) by (destruct HS as (Hs & _); lia).
    destruct (borrow_word _ _ _ _ _ HS Hnt) as (u & Hu & Eu & ETv).
    assert (Hok : okW (lowW T M)) by (apply (borrow_D _ _ _ _ _ HS); lia).
    destruct n as [|n]; [lia|]. rewrite Eu in Hok.
    destruct (cl_C n M u Hu Hok ltac:(rewrite <- Eu; apply lowW_length)) as [HC HZ].
    rewrite ETv in HC, HZ. split; [exact HC|]. exists u. split; [exact Hu|].
    replace (k0 - 1)%nat with n by lia. exact HZ.
  - destruct n as [|n]; [lia|].
    destruct (borrow_next _ _ _ _ _ HS) as [Hge HS'].
    destruct (IH n (S t) (S M) _ _ ltac:(lia) ltac:(lia) HS') as [HC' HZ'].
    assert (Hok : okW (lowW T M)).
    { destruct (Nat.lt_ge_cases t k0) as [Ht|Ht]; [exact (borrow_W _ _ _ _ _ HS Ht0 Ht)|].
      apply (borrow_D _ _ _ _ _ HS Ht). lia. }
    destruct n as [|n]; [lia|]. split.
    + change (CL (S (S n)) M T) with
        (T mod 4 = 0 /\ T < p4 (S M) /\ okW (lowW T M) /\
         2 * p4 (S (S n)) <= 4 * T /\ CL (S n) (S M) (4 * T - 2 * p4 (S (S n)))).
      split; [exact (borrow_mod4 _ _ _ _ _ HS)|]. split; [destruct HS as (_ & _ & _ & _ & _ & H); exact H|].
      split; [exact Hok|]. split; [exact Hge | exact HC'].
    + exact HZ'.
Qed.
Theorem borrow_from t n M T m : BorrowStage t n M T m -> (t0 <= t)%nat -> (k0 <= n)%nat ->
  CL n M T /\ exists u, NF u /\ ZF n M T = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof. intros HS Ht Hn. exact (borrow_WD (n - k0) n t M T m ltac:(lia) Ht HS). Qed.
End Slope.

From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e67_step lin3e70_step lin3e72_run lin3e72_ind lin3e76_stop lin3e106_ev lin3e106_link lin3e140_dth lin3e140_gap lin3e72_join lin3e196_num lin3e65_const.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma sector (F p z a L V T : Z) :
  21 <= a -> p = 46*a+12 -> 15*p <= L -> 4096*(3*L+1) <= F ->
  -61*L-1540*a-480 <= 10*z -> z <= -6*L-154*a-140 -> 0 <= V -> V <= 8*F ->
  15*T = 22*F^2 - 120*(2*p+4+3)*(F+1) - 127 - 30*F*(80*a+28-8*p-30)
        + 5*(3*(64*z+416*L+8888*a+2714) + 3*(V-80*a-26) + 2*F+60*p+238)+90 ->
  4*F^2+100*F <= 3*T <= 5*F^2-100*F.
Proof.
 intros.
 assert (A:120*(2*p+4+3)*(F+1)<=F*(F+1)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (B:0<=120*(2*p+4+3)*(F+1)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (C:30*F*(80*a+28-8*p-30)<=30*F*0) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (D:30*F*(-F)<=30*F*(30*(80*a+28-8*p-30))) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (E:1000000*F<=F*F) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (F*(F+1)) with (F^2+F) in A by ring.
 replace (30*F*(-F)) with (-30*F^2) in D by ring.
 replace (30*F*(30*(80*a+28-8*p-30))) with (30*(30*F*(80*a+28-8*p-30))) in D by ring.
 replace (F*F) with (F^2) in E by ring. lia.
Qed.
Theorem landing_sector m b : Nat.odd m=true ->
  scale m^2 <= 3*landing m b <= 2*scale m^2.
Proof.
  intro Ho. assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  pose proof (tA_even (S m) (seqL m) Hm He HR _ HF) as ET.
  pose proof (tA_mod4 (S m) (seqL m) Hm He HR _ HF) as M.
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & L1 & Z0 & Z1 & V & V1 & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ, ET.
  replace (Z.of_nat (2 * lp (seqL m) + 4)) with (2 * Z.of_nat (lp (seqL m)) + 4) in ET by lia.
  assert (LB:4*scale m^2+100*scale m<=3*tAzE (seqL m)<=5*scale m^2-100*scale m).
  { eapply sector;[exact A|exact P|exact L|lia|exact Z0|exact Z1| | |exact ET];lia. }
  pose proof (a2L_lb m b) as D. destruct (a2_even_bound m b Ho) as [UB R].
  unfold landing. rewrite scale_square, (tAS_oddm m E). unfold eAz,sizeC,qS in *.
  rewrite aL_S. lia.
Qed.

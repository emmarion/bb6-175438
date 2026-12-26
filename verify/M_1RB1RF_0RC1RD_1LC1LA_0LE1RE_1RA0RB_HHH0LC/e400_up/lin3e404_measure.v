From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e15_psi lin3e17_any lin3e50_sweep lin3e82_word lin3e87_free lin3e93_sweep lin3e91_sweep lin3e96_ind lin3e105_tw lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e130_cy lin3e35_cst lin3e136_dv.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem exact_sweep m s0 obj len h P If W G n0 :
  Rep s0 W G -> StepOKC s0 obj len (KV,[h],P,If) -> (h<=1)%nat -> (2<=P)%nat ->
  12*Z.of_nat P+3<=If+Z.of_nat h*p4 (S P) ->
  exists c1, cfgS s0 W (Lpin m) n0 ([S0]^^(N.to_nat G) *> obj 0inf) -[tm]->+
    swCfg m (SwO P 1 c1) /\ swForm (SwO P 1 c1) /\
    If+p4 (S P)-9*Z.of_nat P-5<=Z.of_N (aO 1 c1) /\
    Z.of_N (aO 1 c1)<=Z.of_nat (n0+clS s0 W+N.to_nat G+len)+12*Z.of_nat P+2*p4 (S P)+7 /\
    Z.of_N (aO 1 c1)=Z.of_nat (n0+clS s0 W+N.to_nat G+len)+If+p4 (S P)-4*Z.of_nat P-1.
Proof.
  intros HR HS Hh HP H1.
  set (T := (4 * (If / 4))%Z).
  pose proof (Z_div_mod_eq_full If 4) as ET. pose proof (Z.mod_pos_bound If 4 ltac:(lia)) as HB.
  assert (HT4 : (T mod 4 = 0)%Z) by (unfold T; rewrite Z.mul_comm; apply Z.mod_mul; lia).
  assert (HTle : (T <= If)%Z) by (unfold T; lia).
  assert (HTge : (If - 3 <= T)%Z) by (unfold T; lia).
  assert (HL : (12 * Z.of_nat P <= T + hv [h] * p4 (S P))%Z) by (cbn [hv]; lia).
  destruct (frontierCS obj len s0 KV [h] P If T HS HT4 HTle HL W G HR (Lpin m) n0) as (Z & n' & c & A & B & C & D & E & R & Q).
  rewrite (endV h Z P (Lpin m) n' 0inf A C Hh) in R.
  destruct (sOf_lb h Z P A C Hh) as [SL SU]. rewrite p4_eq in *.
  set (s := sOf h P Z) in *.
  assert (Hs2 : (2 <= s)%N) by (unfold s, sOf; destruct (h =? 1)%nat; lia).
  set (c1 := (3 * s + N.of_nat n' - 3)%N).
  assert (F : rden (FVO P, s, N.of_nat n') (Lpin m) 0inf -[tm]->+ rden (FVO P, 1%N, c1) (Lpin m) 0inf).
  { apply free_to; [cbn [famOK]; lia|exact SU|lia|unfold c1; lia]. }
  exists c1.
  split; [exact (evstep_progress_trans _ _ _ _ R F)|].
  assert (Ea : Z.of_N (aO 1 c1) = 4 + 3 * Z.of_N s + Z.of_nat n') by (unfold aO,c1;lia).
  split.
  - cbn [swForm]. split; [exact HP|]. split; [lia|]. pose proof (LpN3 P) as L3.
    assert (0 < 4 ^ Z.of_nat (S P))%Z by (apply Z.pow_pos_nonneg; lia). lia.
  - pose proof (lin3e35_cst.cellsW_le Z).
    pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S P)) ltac:(lia) ltac:(lia)).
    pose proof (idx3 _ (proj1 (okG_blk _ A))) as J0.
    rewrite Ew_Ev,C in J0.
    rewrite cl_V in Q by (try (cbn [hok];apply Nat.leb_le;lia);intro J;rewrite J in C;cbn in C;lia).
    change (hc [h]) with (3+h)%nat in Q.
    pose proof (LpN3 P).
    unfold Eh in Q. rewrite C in Q.
    unfold s,sOf in Ea. destruct h as [|[|h]];[| |lia];
      cbn [hv Nat.eqb] in Q,Ea;lia.
Qed.

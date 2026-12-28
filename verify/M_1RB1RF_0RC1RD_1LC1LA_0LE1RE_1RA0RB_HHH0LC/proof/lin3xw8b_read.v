From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e111_conv_to_int e122_to_i44_rear e134_to_i06_rear e35_to_e702_origin
 e38_to_e239_charge e478_to_e478_gen e724_to_xv5_poly e77_to_e98_inst e84_to_e734_frozen exi_to_xx3_fit f10_to_f10_stage f80_to_xv9_deep
 v07_to_xw2_touch w58_to_xw2_room xw8_to_xx5_room.
From Coq Require Import List Lia ZArith.
From BusyCoq Require Import Individual62.
From L3 Require lin3b1_jump lin3e17_ret lin3e93_sweep lin3e105_skel lin3e131_tgw.
Import lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e17_ret lin3e20_zone lin3e39_sz lin3e77_real lin3e93_sweep lin3e105_skel lin3e131_tgw lin3e714_reserve
 lin3e714_train lin3e723_intro lin3e723_word lin3e735_band lin3f10_guard lin3f23_bottom lin3i03_meter lin3xw8_marg.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Lemma six_half P w : 512<=P -> P/2<=w -> (p4 (P/2)<=Z.of_N (6*LpN w))%Z.
Proof.
 intros L W. pose proof (lin3e35_hcr.pow4_L w) as E. rewrite <-p4_eq,p4S' in E.
 pose proof (lin3x11_debris.p4_mono (P/2) w W) as M2. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
 pose proof (big_price w ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia)). lia.
Qed.

Import lin3xw8b_num.
Local Opaque thinF.

(* Read the two labels and both words. A direct fit ends the short
   word in K1 at digit one. If it fails, the descent joins the older
   word early. Both routes have identical tape, exit and pair count. *)
Import lin3xv7_read.
Lemma read_pairB (b:bool) x mg P m0 G g1 gf q s :
  x<=1 -> 512<=P -> P mod 4=0 -> ChSz P -> rOK mg -> rOK (mg+1) ->
  markFit P m0 -> markFit P G -> rN G=0 -> readyB b P g1 ->
  priceB P gf -> residueB P gf=3 ->
  Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P ->
  lin3xx3_fit.entryB b x mg P q s ->
  exists o l e, StepM s o l e /\
    margin (mg+1) (p4 (Pnx P)) KV x (q+(4*P+12+(if b then 1-x else 1))) 3 e /\
    forall T, den (trailRuns [m0;G] (sRuns (WOv (2*P+3))++(S0,g1)::runsB P (Some gf) T)) 0inf=o (den T 0inf).
Proof.
  intros X L D4 Ch R0 R Hm Hg G0 Ready Pb Rb Q Lim H. set (p:=2*P+2) in *.
  pose proof (lin3xx3_fit.half_floor P L) as Fo.
  destruct (lin3xx3_fit.marks_prefix b x mg P (P/2) m0 [] G q s
    Fo R0 ltac:(constructor;[exact Hm|constructor]) Hg G0 Q ltac:(cbn [length];lia) H)
    as (o & l & u & S1 & M1 & A).
  cbn [length] in M1. rewrite Nat.add_0_r in M1.
  assert (Ep:2*P+3=p+1) by (unfold p;lia).
  assert (Q0:64<=q) by (unfold Pnx in Q;lia). pose proof (Nat.Div0.mul_div_le P 2).
  assert (Exit:exists n a, StepM u (lin3xs8_ladfold.ladO p g1 gf) n a /\
    margin (mg+1) (p4 (Pnx P)) KV x (q+(4*P+12+(if b then 1-x else 1))) 3 a).
  { destruct Ready as [Fit|(w & Wh & CB & Eb)].
    - set (d:=if b then 0 else x).
      assert (D:d<=1) by (unfold d;destruct b;lia).
      destruct (lin3xx3_fit.direct_word b x (mg+1) P (P/2) p g1 1 (S (S q)) u
        D R Fo ltac:(lia) ltac:(unfold Pnx;lia) Fit ltac:(lia) ltac:(lia) M1)
        as (a & S2 & M2).
      set (j:=S (S q)+p+2+d) in *.
      destruct (lin3xu3_core.lone_word (mg+1) P (1-x) j a gf (Nat.le_sub_l _ _) (proj1 R)
        ltac:(lia) D4 Ch ltac:(unfold j;lia) ltac:(unfold j;lia) Pb Rb M2) as (e & V & M).
      eexists. exists e. split.
      + unfold lin3xs8_ladfold.ladO. rewrite <-Ep.
        exact (StepM_trans _ _ _ _ _ _ _ S2 (vitemVM_ok _ _ _ V)).
      + replace (1-(1-x)) with x in M by lia.
        replace (q+(4*P+12+(if b then 1-x else 1))) with (j+(1-x)+(2*P+3)+3)
          by (unfold j,d;destruct b;lia). exact M.
    - destruct (full_cost P gf ltac:(lia) D4 Pb Rb) as (J & W & Z0).
      pose proof (lin3w59_bridge.bnE_bneed (2*P+3) gf (bchk_fz _ _ (child_length _ Ch) ltac:(lia) J)) as E.
      rewrite <-E,Ep in J,W,Z0.
      pose proof (F_half P L) as F. pose proof (low_F P 0 ltac:(lia)) as (K & _).
      pose proof (six_half P (p-1) L ltac:(lia)).
      pose proof (lin3x11_debris.p4_mono (P/2) (p+1) ltac:(lia)).
      destruct (ladder_step b (thinF P) (mg+1) (Pnx P) p w x (S (S q)) u g1 gf X R
        ltac:(unfold Pnx;lia) ltac:(unfold Pnx;lia) ltac:(lia) CB J
        ltac:(intros;apply cost_F;lia) ltac:(lia) ltac:(lia) Eb ltac:(lia) ltac:(destruct b;exact M1))
        as (a & S2 & M).
      eexists. exists a. split;[exact S2|]. rewrite Z0 in M.
      replace (q+(4*P+12+(if b then 1-x else 1))) with (S (S q)+2*p+6+(if b then 1-x else 1)) by lia.
      exact M. }
  destruct Exit as (n & a & S2 & M).
  do 2 eexists. exists a. split;[exact (StepM_trans _ _ _ _ _ _ _ S1 S2)|]. split;[exact M|].
  intro T. cbn [app] in A. rewrite A,sRuns_den. replace (2*P+3) with (S p) by lia. rewrite WOv_fzB by lia.
  cbn [den]. rewrite frozen_rear. unfold lin3xs8_ladfold.ladO. rewrite <-Ep. reflexivity.
Qed.

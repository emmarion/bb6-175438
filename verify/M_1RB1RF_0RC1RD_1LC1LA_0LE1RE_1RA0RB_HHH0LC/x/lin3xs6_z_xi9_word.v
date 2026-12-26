(* lin3xs6_z_xi9_word: lin3xi9_word WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xi9_word. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e136_foldv lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_place lin3e35_kap lin3e37_lean lin3e456_mar lin3e51_wakef lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e93_sweep lin3e96_ind lin3f01_enter lin3f01_trail lin3f10_guard lin3xs6_z_f10_guard lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i39_walk lin3xs6_z_i39_walk lin3r_rules lin3v04_frozen lin3xs6_z_v04_frozen lin3v04_pass lin3xs6_z_v04_pass lin3v07_zero lin3xs6_z_v07_zero lin3v07_marg lin3xs6_z_v07_marg lin3v07_mpass lin3v07_osite lin3i44_pass lin3xs6_z_i44_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e221_full lin3e223_place lin3e221_blocks lin3e35_kap lin3e700_space lin3e705_end lin3e96_ind lin3f01_trail lin3f01_enter lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f01_trail lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e213_train lin3e216_room lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3i03_meter lin3i39_walk lin3xs6_z_i39_walk lin3e731_render lin3e136_foldv lin3e51_wakef lin3e17_law lin3v04_frozen lin3xs6_z_v04_frozen lin3e93_sweep.
From L3 Require Import lin3xi9_word.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem short_entered M m qe c b g rest R Rr src :
 let ka:=S m+2 in let p:=2*PK ka+2 in
 3<=ka -> 64<=qe -> 4*PK ka<=qe -> qe+4*PK ka+16<=lin3e707_train.ceiling ka ->
 (b=false -> c=lin3e105_skel.rN g) -> (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) ->
 lin3v07_mpass.shortPrice ka g rest -> lin3v07_osite.shortPriceO ka g rest ->
 den R 0inf=fzB p ([S0]^^rest *> den Rr 0inf) ->
 lin3xs6_z_i44_pass.enteredM M m b qe c R src ->
 exists dst,src -[tm]->* dst /\
  metAt M m (margin 9 (p4 (upperP ka)) K1 0 (qe+p+(if b then 2 else 3))
    (lin3e105_skel.rN (N.of_nat rest-(if b then lin3e126_foldz.bneedG p else lin3v07_zero.bnE p)))) (den Rr) dst.
Proof.
 intros ka p K Q64 Q4 Qc Cf Cc PrE PrO HR En1.
 destruct PrE as (_ & _ & Bc & Clo & Chi). destruct PrO as (Rg & _ & Bo & Olo & Ohi). fold p in Bc,Clo,Chi,Bo,Olo,Ohi.
 rewrite Rg in Cf,Cc. change (4+0 mod 2) with 4 in Cc.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 set (Qe:=fun e:sst=>margin 9 (p4 (upperP ka)) K1 0 (qe+p+(if b then 2 else 3))
   (lin3e105_skel.rN (N.of_nat rest-(if b then lin3e126_foldz.bneedG p else lin3v07_zero.bnE p))) e).
 assert (St:forall s0,entryR 9 (p4 (upperP (S m+2))) b qe c s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den R 0inf=ob (den Rr 0inf)).
 { intros s0 Me. change (S m+2) with ka in Me. unfold entryR in Me.
   assert (Lim:qe+p+1<=lin3e714_train.limit (upperP ka)).
   { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. nia. }
   assert (Qc2:qe+p+1<=(4*P0K ka+16)^2).
   { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. nia. }
   pose proof (small_cost (P0K ka) qe ltac:(lia) ltac:(lia)) as V0.
   pose proof (small_cost (P0K ka) (qe+p) ltac:(lia) ltac:(lia)) as V1.
   pose proof (small_cost (P0K ka) (qe+p+1) ltac:(lia) ltac:(lia)) as V2.
   destruct b.
   - pose proof (LpN_Z (p-1)) as Lz. rewrite <-p4_eq,fourS in Lz.
     pose proof (compare_p4 (P0K ka) (p-1) ltac:(unfold p;lia)) as Cp.
     pose proof (compare_p4 (p-1) (upperP ka) ltac:(unfold p;lia)) as Cu.
     destruct (lin3xs6_z_v07_marg.short_word 9 (upperP ka) p 0 qe c s0 (N.of_nat rest)
       ltac:(unfold rOK;lia) ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
       ltac:(lia) ltac:(lia) Bc ltac:(lia) ltac:(lia) Me) as (e & E & Mf).
     do 2 eexists. exists e. split;[exact (lin3v07_marg.short_motion _ _ _ _ E)|]. split;[exact Mf|].
     rewrite Nat2N.id. exact HR.
   - rewrite (Cf eq_refl) in Me.
     pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
     pose proof (compare_p4 (P0K ka) p ltac:(unfold p;lia)) as Cp.
     pose proof (compare_p4 p (upperP ka) ltac:(unfold p;lia)) as Cu.
     destruct (lin3xs6_z_v07_zero.zero_word 9 (upperP ka) p qe s0 (N.of_nat rest)
       ltac:(unfold rOK;lia) ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
       ltac:(lia) ltac:(lia) Bo ltac:(lia) Me) as (e & E & Mf).
     do 2 eexists. exists e. split;[exact (lin3v07_zero.zero_motion _ _ _ _ E)|]. split;[exact Mf|].
     rewrite Nat2N.id. exact HR. }
 exact (met_step _ m _ Qe _ (den Rr) src St En1).
Qed.

From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3d28_dd lin3d31_child lin3e0_fastphi lin3e105_skel lin3e108_l1 lin3e108_l1s lin3e111_int lin3e111_marg lin3e12_ret lin3e17_val lin3e20_zone lin3e331_unit lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e709_body lin3e709_render lin3e709_stage lin3e709_walk lin3e714_reserve lin3e93_sweep lin3f10_body lin3f10_cycle lin3f10_guard lin3f10_stage lin3f13_dead lin3h96_walk lin3i03_meter lin3v21_tight.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3f79_base lin3f11_walk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d28_dd lin3e12_ret lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require Import lin3f11_walk.
From L3 Require lin3v21_three lin3e111_marg lin3f14_child lin3f14_frozen lin3v16_word lin3e51_sweepv lin3f79_base lin3e105_skel.
From L3 Require Import lin3e37_lean lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require Import lin3xt6_core.
From L3 Require lin3xu9_walk lin3xu4_word lin3v07_zero lin3v07_marg lin3xb8_zeron lin3xh4_ssite lin3x04_pass lin3i39_walk lin3f11_walk lin3i03_walk lin3x04_series lin3e126_foldz lin3e82_word lin3f12_gap lin3m2_ahalf lin3e77_real lin3e105_skel.
(* lin3xv3_num: the numbers of a cascade with a SMALL GAP behind the train.
   gapSizeR   : 256 X^2 .. 40 p4 (upperP) cells, 3 mod 4 (CrossFour's `produced`, lin3f14_gap.cycle_band; the big gap of the other stops too);
   wordPriceR : lin3xu9_walk.wordPriceP with the lower bound p4 (P0K) in place of p4 (upperP), which is all the register asks;
   dropsRearR : lin3xu9_route.dropsRear with that price.  No register, no old base. *)
Local Notation rN := lin3e105_skel.rN.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bchkG := lin3e126_foldz.bchkG.
Definition gapSizeR ka w := (256*(p4 (PK ka)*p4 (PK ka))<=Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3)%Z.
Definition wordPriceR ka p (rest:nat) :=
 bchkG p (N.of_nat rest)=true /\ (p4 (P0K ka)<=Z.of_N (N.of_nat rest-bneedG p)<=64*p4 (upperP ka))%Z /\
 rN (N.of_nat rest-bneedG p)=3 /\
 (lin3v07_zero.bnE p<=N.of_nat rest)%N /\ (p4 (P0K ka)<=Z.of_N (N.of_nat rest-lin3v07_zero.bnE p)<=64*p4 (upperP ka))%Z /\
 rN (N.of_nat rest-lin3v07_zero.bnE p)=3.
Definition dropsRearR ka (vs:list N) (g:N) p rest (R Rr:list run) :=
 p+length vs=2*PK ka+2 /\ P0K ka+1<=p /\ Forall (lin3e707_token.broad ka) vs /\ (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ rN g=0 /\
 den R 0inf=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> den Rr 0inf /\ wordPriceR ka p rest.
Lemma price_weak ka p rest : 3<=ka -> lin3xu9_walk.wordPriceP ka p rest -> wordPriceR ka p rest.
Proof.
 intros K (A & (B1 & B2) & C & D & (E1 & E2) & F). pose proof (compare_p4 (P0K ka) (upperP ka) ltac:(unfold upperP,Pnx,PK;lia)) as M. unfold wordPriceR. repeat split;try assumption;lia.
Qed.

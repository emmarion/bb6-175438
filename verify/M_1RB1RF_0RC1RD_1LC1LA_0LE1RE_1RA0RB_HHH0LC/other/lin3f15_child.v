From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e136_foldv lin3e20_zone lin3e213_pair lin3e222_pair lin3e223_place lin3e35_kap lin3e51_wakef lin3e731_render lin3e77_real lin3e93_sweep lin3f01_enter.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_pair lin3e222_pair lin3e223_place lin3e35_kap lin3f01_enter lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3e699_pin.measured.
From L3 Require Import lin3e77_real lin3e136_foldv lin3e731_render lin3e51_wakef lin3e93_sweep.
Local Open Scope nat_scope.
Lemma older_item k g Rr :
 den (olderRuns k g Rr) 0inf=itemV (Bword (PK k) (N.of_nat g)) (den Rr 0inf).
Proof.
 rewrite older_runs. unfold olderGap,sizeM.
 replace (PEof (PK k)) with (S (2*PK k+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia.
 unfold Bword,asItem. cbn. rewrite Nat2N.id. reflexivity.
Qed.
Definition rearPrice k cr :=
 bchk (2*PK k+3) (N.of_nat cr)=true /\
 (p4 (upperP k)<=Z.of_N (N.of_nat cr-bneed (2*PK k+3))<=64*p4 (upperP k))%Z.

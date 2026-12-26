From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e17_ret lin3e17_val lin3e20_zone lin3e51_sweepv lin3e718_object lin3e77_real.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e77_real lin3e17_ret lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e718_object.
Local Open Scope nat_scope.
Definition asItem o := VW (WO (ZO o)).
Definition Aword p g := asItem (OA (match p with 0=>[6%N] | _=>dtsN p end) g).
Definition Bword p g := asItem (OB (2*p+3) g).
Lemma Aword_exact p g R :
 den (runsA p (Some g) R) 0inf=itemV (Aword p g) (den R 0inf).
Proof.
 destruct p as [|p];[reflexivity|]. exact (view_unit [] (S p) g R ltac:(lia)).
Qed.
Lemma Bword_exact p g R :
 den (runsB p (Some g) R) 0inf=itemV (Bword p g) (den R 0inf).
Proof.
 unfold runsB. rewrite sRuns_den. cbn [den].
 replace (PEof p) with (S (2*p+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia.
 reflexivity.
Qed.

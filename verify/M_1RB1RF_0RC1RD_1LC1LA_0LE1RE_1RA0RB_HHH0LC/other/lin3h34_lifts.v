From L3 Require lin3e229_hit lin3e267_law lin3e270_range lin3e40_w3.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e272_lift lin3e272_residue lin3e273_merge lin3e9_inv.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Theorem frozen_hit ka w b c d : (3<=ka)%nat ->
 frozenLifts (contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 let P:=lin3e270_range.sizeAt ka 1 in let Y:=lin3e229_hit.hitValue P d (lin3e229_hit.hitCost P b c) in
 b mod mZ (ka+9)=lin3e267_law.residue ka (ka+9) 1 -> c mod mZ (ka+9)=lin3e267_law.residue ka (ka+9) 1 -> 0<=Y ->
 gate (contactWidth ka) (ka+9) (S (ka+9)) w (Z.to_N Y mod 4^N.of_nat (S (S (ka+9))))=true.
Proof.
 intros K L P Y B C Y0.
 pose proof (collision_residue ka 1 (ka+9) b c d K (lin3e41_fin.Hj9 ka K)
   ltac:(pose proof (lin3e40_w3.P3_ka ka K);lia) B C) as H.
 fold P in H. fold Y in H.
 unfold gate. rewrite (apply_lifts (contactWidth ka) (ka+9) w _ Y Y0 L H). apply Bool.orb_true_r.
Qed.

From L3 Require lin3e11_inv lin3e20_zone lin3e316_place lin3e319_cut lin3e341_stored lin3e38_lvl.
From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e319_cut lin3e316_place lin3e341_stored.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma unpack_two xs G ys H a b Rt :
 behind row5 [high5] (xs,G,None,None) [(ys,H,Some a,Some b)] 14 Rt =
 trailRuns (gapsOf (PL 5 2) (skipn 14 xs)++[G])
  (trailRuns (gapsOf (PL 5 3) ys++[H]) (runsA (PL 5 3) (Some a) (runsB (PL 5 3) (Some b) Rt))).
Proof. reflexivity. Qed.
Local Opaque lin3e41_tow.InvLd lin3e336_rows.marks_ok behind lin3e123_tg.inGZ.

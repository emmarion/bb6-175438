From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e11_inv.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_counts.
From Coq Require Import String.
From L3 Require Import lin3e255_clock lin3e42_fast lin3e466_merge lin3e341_stored lin3e316_place lin3e20_zone lin3e336_rows lin3e466_split lin3e345_join lin3e344_word.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Lemma read_frozen d e es st hi ts i Rt :
 let P:=dP d in
 RegA P -> residues d -> TowD (d::e::es) -> TInv (d::e::es) (st::hi::ts) ->
 digit st=2 -> HighB P (brief st) ->
 exists gf, frozen_high P gf /\ cap_train P (List.length (rsOf st)-i)
    (behind d (e::es) st (hi::ts) i Rt) gf
    (runsZ (Pnx P) (zoneT (e::es) (hi::ts) []) Rt).
Proof.
 intros P Reg Res D T Ph B.
 pose proof (stored_marks d st (proj1 Reg) Res (proj1 D) (proj1 T)) as M.
 destruct (link_exists d e es st hi ts (proj1 (proj2 D)) T) as (u & Link & _).
 destruct st as [[[xs G] [g|]] [gf|]];try discriminate Ph.
 pose proof (merge_marker _ _ _ _ _ _ Reg Res (proj1 D) Link) as End.
 exists gf. split;[exact B|]. exists (gapsOf P (skipn i xs)),G. split;[reflexivity|].
 split;[unfold gapsOf;rewrite length_map,length_skipn;reflexivity|].
 exact (conj (trim_marks _ _ i M) End).
Qed.

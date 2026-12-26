From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e257_budget.
From Coq Require Import String.
From L3 Require Import lin3e290_route lin3e288_class lin3e336_rows lin3e42_fast lin3e466_own lin3e344_train lin3e40_lvg lin3e41_cyc.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem merge_marker d e rs G gf u :
 let P:=dP d in
 RegA P -> residues d -> LvD d ->
 betweenD d e (rs,G,None,Some gf) u -> end_high P G.
Proof.
 intros P R [K [_ Mod]] D (xs & Y & H & N & _ & L).
 destruct L as [E|(a & Fa & Ca & [E|(b & Fb & Cb & [E|(c & Fc & Cc & E)])])].
 - discriminate.
 - unfold plS in E. discriminate.
 - unfold mgS in E. injection E as _ J _.
   destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ D xs a 4096%N
     (proj1 H) Fa Ca (N.le_refl _)) as (_ & Tr & _).
   destruct (last_valid d _ b D Tr Fb Cb) as (M & Z0 & B).
   pose proof (max_width d D) as W.
   rewrite J. apply own_band;[exact R|exact K|exact (Mod _ M)|exact Z0|].
   unfold P. lia.
 - unfold plS in E. discriminate.
Qed.

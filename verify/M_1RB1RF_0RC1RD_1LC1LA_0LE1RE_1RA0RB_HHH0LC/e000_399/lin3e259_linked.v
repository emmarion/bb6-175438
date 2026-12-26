From L3 Require lin3e255_clock lin3e257_budget lin3e258_scale lin3e259_move lin3e259_origin lin3e34_tr lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e34_tr lin3e38_up lin3e257_budget lin3e259_origin lin3e258_scale lin3e259_move.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma determined_initial d e rs G u :
 LvD d -> rs<>[] -> InvLd d (rs,G,None,None) -> linked0 d e rs G u ->
 determined d (rs,G,None,None) u.
Proof.
 intros D N H B. split;[exact H|]. split;[exact N|]. intros r F.
 destruct (recover_initial d e rs G u r D N H F B) as [E A].
 split;[|exact A].
 change ((r,recover d 0 (length rs) r)=(r,(length rs,G,None,None))). rewrite E. reflexivity.
Qed.
Local Opaque determined initialD lin3e9_unit.KR lin3e35_kap.PK.
Theorem linked_determined d e s u :
 LvD d -> fixedClass d -> betweenD d e s u -> determined d s u.
Proof.
 intros D K (rs & G & H & N & B & U).
 pose proof (determined_initial d e rs G u D N H B) as Z0.
 destruct U as [->|(a & A & CA & U)];[exact Z0|].
 set (s0:=((rs,G,None,None):lst)).
 pose proof (determined_slot d s0 u a D K Z0 A CA I) as Z1.
 destruct U as [->|(b & B1 & CB & U)];[exact Z1|].
 set (s1:=slot d a s0).
 pose proof (determined_slot d s1 u b D K Z1 B1 CB I) as Z2.
 destruct U as [->|(c & C & CC & ->)];[exact Z2|].
 exact (determined_slot d (slot d b s1) u c D K Z2 C CC I).
Qed.
Theorem linked_summary d e s u r :
 LvD d -> fixedClass d -> betweenD d e s u -> Firstd d r (rsOf s) ->
 let a:=digit s in let n:=length (rsOf s) in
 recover d a n r=brief s /\ incoming d a n r=u.
Proof.
 intros D K B F a n.
 destruct (proj2 (proj2 (linked_determined _ _ _ _ D K B)) r F) as [E A].
 split;[exact (f_equal (@snd Z fields) E)|exact A].
Qed.

From L3 Require lin3e131_foldw lin3e136_foldv lin3e731_render.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e131_foldw lin3e136_foldv lin3e731_render.
Local Open Scope nat_scope.
Definition prepend {A} (f:A->vitem) o xs :=
 match o with None=>xs | Some a=>f a::xs end.
Definition marksBefore gs xs := List.map (fun g=>VW (WM g)) gs++xs.
Definition addRow P gs a b xs :=
 marksBefore gs (prepend (Aword P) a (prepend (Bword P) b xs)).

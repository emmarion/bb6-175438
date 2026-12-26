From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Z.pow.
Local Open Scope nat_scope.
Local Opaque Z.pow.
Local Open Scope nat_scope.
Definition tenLow D (w:list lev) := match w with (_,Some _,Some _)::_ => 3*D+9 | _ => 0 end.
Definition tenLen (w:list lev) := match w with (gs,_,_)::_ => length gs | [] => 0 end.
Definition tenShape (w:list lev) := exists gs y g rest,w=(gs,Some y,Some g)::rest /\ length gs=6.

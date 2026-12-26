From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e223_place lin3e338_segment lin3e420_clock lin3e444_six lin3e446_cuts lin3e447_six lin3e447_space lin3e454_base lin3e461_rows lin3e462_span lin3e463_origin lin3e464_piece lin3e464_six_run lin3e464_start lin3e465_back_run lin3e465_origin lin3e465_sweep lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e420_clock lin3e444_six lin3e446_cuts lin3e447_space lin3e447_six lin3e223_place lin3e454_base.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
From L3 Require Import lin3e462_span lin3e464_start lin3e464_piece lin3e463_origin lin3e461_rows lin3e223_place lin3e465_sweep lin3e338_segment.
Local Open Scope nat_scope.
Local Opaque lin3e463_keep.Store bottomSix reset800 lin3e465_origin.lower795.
From L3 Require Import lin3e465_origin.
Theorem before_two :
 exists R T base src, lower795 T /\ SectionR higher_rows R T /\ c0 -[tm]->+ src /\
 border_read (upperP 6) (Pnx (upperP 6)) 17 base R /\ saved6 base src.
Proof.
 destruct lin3e465_back_run.blank800 as (R & T & entry & Origin & P & Hi & A).
 destruct (start_border 2 false bottomSix R 3 24 fourMode 800 (reset800 2) entry prefix6 stack6
     ltac:(lia) (budget6 800 ltac:(lia)) eq_refl last422 pos6 res6 lin3e464_six_run.margin800 eq_refl start_stack A)
   as (base & src & K & B & E).
 exists R,T,base,src. split;[exact Origin|]. split;[exact (pair_section _ _ _ _ _ Hi)|].
 exact (conj (progress_trans _ _ _ _ P K) (conj B E)).
Qed.

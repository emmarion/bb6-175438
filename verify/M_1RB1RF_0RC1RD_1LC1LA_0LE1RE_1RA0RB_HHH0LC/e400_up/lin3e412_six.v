From L3 Require lin3e20_zone lin3e221_loop lin3e233_train lin3e251_deposit lin3e257_forget lin3e281_clear lin3e366_train lin3e386_fund lin3e388_link lin3e394_scale lin3e409_rows lin3e412_range.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e251_deposit lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e388_link lin3e394_scale lin3e233_train lin3e366_train lin3e409_rows lin3e281_clear lin3e257_forget lin3e412_range lin3e20_zone.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma past_child n p :
 let h:=height (threeD (level n) 3) (returnSize n) p in
 Pnx (front4 (level n))<=h.
Proof.
 intros h. change h with (S (p+S (acrossSize n))).
 unfold acrossSize,sizeD,z3. change (outgoing n) with (S (Pnx (front4 (level n)))). lia.
Qed.
Lemma marked_reset prev v : empty_top prev (N.of_nat v)=cleared (markers prev) v.
Proof. unfold empty_top,cleared. rewrite Nat2N.inj_sub. reflexivity. Qed.
Local Opaque lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e369_relay.RelayAt lin3e280_gap.rebuild installed_train.

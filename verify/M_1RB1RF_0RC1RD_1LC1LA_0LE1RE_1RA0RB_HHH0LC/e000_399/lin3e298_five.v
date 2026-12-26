From BusyCoq Require Individual62 TM.
From L3 Require lin3e251_size lin3e254_loop lin3e255_depth lin3e257_budget lin3e296_five lin3e296_five_run lin3e296_ready lin3e298_depth.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_depth lin3e257_budget lin3e254_loop lin3e251_size lin3e296_ready lin3e298_depth lin3e296_five.
Import ListNotations.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e137_cnt.cntA lin3e289_level.cost lin3e289_level.output.
Local Opaque lin3e264_forecast.predict lin3e268_profile.higher.
Theorem five_contact_input :
 exists L R v g c, let top:=brief (full4 5 v g) in
 c0 -[L3]->+ c /\
 forall depth, 7<=depth ->
 ReturnBlock depth /\ 3<=depth /\ 15<turns depth /\
 ready_at 1 1 true L R 3 12 13 3 14 15 0 8 1 64 top c 100 15 scale256.
Proof.
 destruct lin3e296_five_run.ready_five_640 as (L & R & v & g & c & Run & Ready).
 exists L,R,v,g,c. intro top. split;[exact Run|]. intros depth D.
 destruct (fits_seven depth D) as [K I0].
 exact (conj (proj2 (each_depth depth K)) (conj K (conj I0 Ready))).
Qed.

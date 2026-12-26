From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e369_depth lin3e368_opening lin3e374_dates lin3e375_entry lin3e257_measured lin3e374_clock lin3e375_size lin3e238_cross.
Import ListNotations.
From L3 Require Import lin3e377_exit lin3e283_scheme lin3e377_prices lin3e93_sweep.
Local Open Scope nat_scope.
Definition oneClock n l r y f c :=
 let ka:=level n in let p:=middleSize n in let irr:=branch n in
 (p4 p<=Z.of_nat y<=120*p4 p)%Z /\
 exists g Rt, f=farArg irr p g /\
 (needFar irr (even4 ka) p<=Z.of_nat g)%Z /\
 rearIn irr p g r=den Rt 0inf /\
 onClock n l Rt afterMode 4 (2,N.of_nat (y-2),None,None) c.
Lemma read_single n l Rt y c ss :
 let ka:=level n in let irr:=branch n in
 scheduled [lowD ka 3] ss afterMode 4 (2,N.of_nat (y-2),None,None) ->
 TowerBoth n irr (pairsB irr 2 4) (indexB irr 2 4) (waitB irr 2 4) l Rt [lowD ka 3] ss c ->
 exists rs, length rs=2 /\ freshState n l Rt rs y c.
Proof.
 intros ka irr. destruct ss as [|[[[rs g] a] b] t];[contradiction|].
 intros (_ & -> & E) (T & Al & R).
 change ((length rs,g,a,b)=(2,N.of_nat (y-2),@None N,@None N)) in E.
 injection E as Len G A B. subst g a b.
 exists rs. exact (conj Len (conj (conj (proj1 Al) (conj I I)) (conj Al R))).
Qed.

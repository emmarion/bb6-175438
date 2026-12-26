From L3 Require Import lin3e11_inv.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e257_forget lin3e257_budget lin3e263_scheme lin3e263_rule lin3e41_tow lin3e34_tr lin3e280_gap lin3e258_forecast lin3e259_shape lin3e8_arith lin3e38_up lin3e257_link lin3e261_pay lin3e263_tick lin3e20_zone.
Local Open Scope nat_scope.
Definition empty_row d r st a : lst :=
 (removelast (newL (dP d) r (rsOf st)),(a-2)%N,None,None).
Definition empty_top top a : fields := (markers top,(a-2)%N,None,None).
Fixpoint cleared ds ss r a {struct ds} : list lst :=
 match ds,ss with
 | d::t,s::u=>
   let tag:=match t with []=>a | _::_=>coin d r s end in
   empty_row d r s tag::cleared t u (forecast d r (brief s)) a
 | _,_=>[]
 end.
Fixpoint install ds ss R {struct ds} :=
 match ds,ss with
 | d::t,s::u=>runsZ (dP d) [lvOf (dP d) s] (install t u R)
 | _,_=>R
 end.
Lemma installed ds ss r a R :
 install ds (cleared ds ss r a) R=rebuild ds ss r a R.
Proof.
 revert ss r. induction ds as [|d t IH];intros [|s u] r;try reflexivity.
 cbn [cleared install rebuild]. rewrite IH. reflexivity.
Qed.
Lemma empty_fields d r s a :
 brief (empty_row d r s a)=empty_top (brief s) a.
Proof.
 unfold empty_row,empty_top,newL. cbn [brief].
 rewrite removelast_length,trR_length,length_map,marker_brief. reflexivity.
Qed.
Lemma empty_dated d r s a mode Q :
 dated mode Q (brief s) -> fullAt Q=true ->
 dated mode (Q+1) (brief (empty_row d r s a)).
Proof.
 intros A C. rewrite empty_fields.
 destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
 pose proof (dated_reset d mode Q r rs G g gf A) as E.
 unfold dated in E |- *. cbv zeta in E.
 destruct E as (T & P & M).
 split;[exact T|]. split;[exact P|].
 unfold retained,returnedD in M. cbn [brief markers] in M.
 unfold newLv in M. rewrite removelast_length,trR_length,length_map in M. exact M.
Qed.

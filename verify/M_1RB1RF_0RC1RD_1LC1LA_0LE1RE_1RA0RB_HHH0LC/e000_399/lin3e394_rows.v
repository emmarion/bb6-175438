From BusyCoq Require Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c3_marker lin3e203_ret lin3e20_asc lin3e20_zone lin3e230_cost lin3e233_mark lin3e257_budget lin3e257_gate lin3e258_forecast lin3e276_enter lin3e276_trail lin3e277_rows lin3e279_rows lin3e359_return lin3e394_odd lin3e41_tow lin3e9_inv lin3r_round lin3r_rules.
From L3 Require Import lin3e233_mark.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows lin3e276_enter lin3e258_forecast lin3e41_tow lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_gate lin3e257_budget lin3e20_asc lin3e276_trail lin3e9_inv lin3e279_rows lin3e394_odd lin3e359_return lin3e203_ret.
Local Open Scope nat_scope.
Fixpoint crossed_rows ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ after_db (S (Pnx P)) p b v0 dst
                        (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf))
    | _::_=>crossed_rows tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque after_db lin3e246_phase.stoppedOdd left_labels measured_child thirdGap.
Lemma rows_cross ds ss r s n l Rt p b v c :
 scales3 (child_size ds) (p-2) -> (power p<=Z.of_nat b)%Z ->
 mk6 *> trainE p b v=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->* dst /\ crossed_rows ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H B E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T). rewrite <-E in T.
   destruct (odd_cross (S (Pnx (dP d))) p b v c _ _ _ _ H B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H B E T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.

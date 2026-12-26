From BusyCoq Require TM.
From L3 Require lin3e203_ret lin3e20_asc lin3e20_zone lin3e230_cost lin3e233_mark lin3e233_train lin3e257_budget lin3e257_gate lin3e258_forecast lin3e276_enter lin3e276_trail lin3e279_rows lin3e366_train lin3e394_rows lin3e401_scale lin3e41_tow lin3e476_step lin3e605_split lin3e93_sweep lin3e9_inv lin3r_round lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e394_rows lin3e20_asc lin3e20_zone lin3e230_cost lin3e257_budget lin3e257_gate lin3e258_forecast lin3e276_enter lin3e276_trail lin3e41_tow lin3e9_inv lin3r_round lin3e605_split lin3e233_mark lin3e203_ret lin3e233_train lin3e401_scale lin3e366_train lin3e279_rows lin3e476_step lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Fixpoint keptRows ds ss r s n l p b bare rear src dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ keptLeaf bare rear (S (Pnx P)) p b src
                        (ls l (btoks Bs)) (u,Z.to_N (thirdGap P gf)) dst
    | _::_=>keptRows tail t (forecast d r v) u m (ls l (btoks Bs)) p b bare rear src dst
    end
 | _,_=>False
 end.
Local Opaque keptLeaf lin3e394_odd.after_db left_labels measured_child thirdGap.
Theorem through_rows ds ss r s n l p b bare rear c :
 let q:=child_size ds in
 scales3 q (p-2) -> 2<=rear ->
 (power p<=Z.of_nat b<=p4 (z3 q (p-2)))%Z ->
 far_scale (sizeD q (p-2)) (farSize bare rear) ->
 crossed_rows ds ss r s n l p b (right_at bare rear) c ->
 exists dst,c -[tm]->* dst /\ keptRows ds ss r s n l p b bare rear c dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l q H U B D T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] w];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & R).
   destruct (rear_split bare rear (S (Pnx (dP d))) p b c _ _ _ _ H U B D R)
     as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH w _ _ _ _ H U B D T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.

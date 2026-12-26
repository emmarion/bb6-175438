From L3 Require Import lin3e213_train.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_gate lin3e9_inv lin3e279_rows lin3e34_tr lin3e292_room lin3e292_return lin3e292_choose lin3e292_price lin3e293_unwind lin3e624_vsend lin3r_round lin3e625_rows lin3e422_light lin3e626_limit lin3e233_middle lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint leafReading ds (ss:list lst) r {struct ds} : Z :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    match tail with
    | []=>reading (dP d) (outR d r (length rs)) g (Z.to_N (thirdGap (dP d) gf))
    | _::_=>leafReading tail t (forecast d r (length rs,G,Some g,Some gf))
    end
 | _,_=>0%Z
 end.
Local Opaque weight reading p4 parity backValue thirdGap outR forecast.
Lemma leaf_receipts ds ss r s n l R c p :
 let q:=child_size ds in let I:=leafReading ds ss r in let o:=parity I in
 light_rows ds ss r -> stopped_rows ds ss r s n l R c ->
 exists B,lin3e233_middle.middle q I /\ (Z.of_nat B<=8*p4 q)%Z /\
 receipt ds ss r p=(o,Z.to_N (backValue o q p I B)) /\
 Vreceipt ds ss r p=(o,N.of_nat (vReturn q p I B+2)).
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l q I o Light T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (_ & _ & Band & _).
   pose proof (proj1 (read_child _ _ _ (Z.to_N (thirdGap (dP d) gf)) _ _ M)) as E.
   exists (weight (dP d) (outR d r (length rs)) g (Z.to_N (thirdGap (dP d) gf))).
   split;[unfold I;cbn [leafReading];rewrite E;exact Band|].
   exact (conj Light (conj eq_refl eq_refl)).
 - exact (IH z _ u m (ls l (btoks Bs)) Light T).
Qed.
Lemma receipt_limits ds ss r s n l R c p :
 let q:=child_size ds in let I:=leafReading ds ss r in let o:=parity I in
 separation q p -> light_rows ds ss r -> stopped_rows ds ss r s n l R c ->
 fst (receipt ds ss r p)=o /\ fst (Vreceipt ds ss r p)=o /\
 (Z.of_N (snd (receipt ds ss r p)-2)<=8192*p4 (p+q))%Z /\
 (Z.of_N (snd (Vreceipt ds ss r p)-2)<=8192*p4 (p+q))%Z.
Proof.
 intros q I o A L T.
 destruct (leaf_receipts _ _ _ _ _ _ _ _ p L T) as (B & M & H & E & F).
 rewrite E,F. cbn [fst snd]. fold q I o.
 split;[reflexivity|]. split;[reflexivity|].
 pose proof (B_cap o q p I B A M H).
 pose proof (V_cap o q p I B A M H).
 pose proof (four_pos (p+q)). unfold vReturn. fold o. lia.
Qed.

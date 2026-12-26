From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any lin3e15_psi lin3e82_word lin3e93_frz lin3e98_frz0 lin3e107_cfold lin3e471_wake lin3f39_nil lin3s3_vdesc lin3e133_vlife lin3e133_vcell lin3e133_foldv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Section VWake.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Lemma v_head_cases g h X I :
 let q:=length X in
 h<=1 -> (8<=Ew X)%Z -> (Eh [h] X=I+Z.of_nat (bres I))%Z ->
 (2*Ew X+Z.of_nat (head_cost q)+4<=8*p4 q*(Z.of_nat h+1))%Z ->
 head_cost q<=6*Lp p ->
 exists Z k c, Z<>[] /\ length Z=S q /\ hok []=true /\
 (Eh [] Z+Z.of_nat c=head_value q I)%Z /\ c<=head_cost q /\
 forall l n r, cfgK KE [h] X l n ([S0]^^(bres I) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgK KE [] Z l (3*k+n) ([S0]^^(6*Lp p-c) *> fbehindV p g r).
Proof.
 intros q Hh H V U R.
 unfold head_cost,head_value,q in *. rewrite p4_eq in U |- *.
 assert (J:mf0 (length X)<=mf (length X)) by (unfold mf0,mf;nia).
 destruct (bres_spec I) as (_ & _ & T).
 destruct (bres I) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (vword_tE_g0_law_hd p Y Hp EY g h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y0 & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   intros. apply progress_evstep. apply Run.
 - destruct (vword_tE_g1_law_hd p Y Hp EY g h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y0 & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (vword_tE_g2_law_hd p Y Hp EY g h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y0 & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (vword_tE_g3_law_hd p Y Hp EY g h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y0 & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
Qed.
Lemma v_nil_cases g X I :
 let q:=length X in
 1<=q -> (8<=Ew X)%Z -> (Eh [] X=I+Z.of_nat (bres I))%Z ->
 (2*Ew X+Z.of_nat (nil_cost q)+4<=8*p4 q)%Z ->
 nil_cost q<=6*Lp p ->
 exists h Z k c, h<=1 /\ okG Z /\ (1<=idx Z)%N /\ length Z=q /\
 (Eh [h] Z+Z.of_nat c=nil_value q I)%Z /\ c<=nil_cost q /\
 forall l n r, cfgK KE [] X l n ([S0]^^(bres I) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgK KE [h] Z l (3*k+n) ([S0]^^(6*Lp p-c) *> fbehindV p g r).
Proof.
 intros q Q H V U R.
 unfold nil_cost,nil_value,q in *. rewrite p4_eq in U |- *.
 assert (J:mf0 (length X)<=mf (length X)) by (unfold mf0,mf;nia).
 destruct (bres_spec I) as (_ & _ & T).
 destruct (bres I) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (vword_tE_g0_law_nil p Y Hp EY g X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
   intros. apply progress_evstep. apply Run.
 - destruct (vword_tE_g1_law_nil p Y Hp EY g X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
 - destruct (vword_tE_g2_law_nil p Y Hp EY g X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
 - destruct (vword_tE_g3_law_nil p Y Hp EY g X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
Qed.
Theorem counted_vhead q I h g :
 h<=1 -> (8<=lval [h] q I)%Z ->
 (2*lval [h] q I+Z.of_nat (head_cost q)+4<=8*p4 q*(Z.of_nat h+1))%Z ->
 head_cost q<=6*Lp p ->
 forall W G, Rep (KE,[h],q,I) W G -> forall l n r,
 exists W' G' n', Rep (woke q p I) W' G' /\
 cfgS (KE,[h],q,I) W l n ([S0]^^(N.to_nat G) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgS (woke q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
 n'+clS (woke q p I) W'+N.to_nat G'+length (fbVL p g)=
 n+clS (KE,[h],q,I) W+N.to_nat G+length (fzWL p Y (NV p+g)).
Proof.
 intros Hh H U R W G T.
 destruct (landingC KE [h] q I W G T ltac:(lia)) as (X & _ & L & V & E & Run).
 eapply (fin_stepC KE [h] I W G KE [] (S q) (head_value q I) (6*Lp p) (head_cost q)
    X (fun r => fzW p Y ([S0]^^(NV p+g) *> r)) (fbehindV p g)
    (fzWL p Y (NV p+g)) (fbVL p g) (fun r => fzW_L p Y (NV p+g) r) (fun r => fbehindV_L p g r) Run R).
 pose proof (v_head_cases g h X I) as A. cbv zeta in A.
 rewrite L in A. apply A;try assumption;lia.
Qed.
Theorem counted_vnil q I g :
 1<=q -> (8<=lval [] q I)%Z ->
 (2*lval [] q I+Z.of_nat (nil_cost q)+4<=8*p4 q)%Z ->
 nil_cost q<=6*Lp p ->
 forall W G, Rep (KE,[],q,I) W G ->
 exists h, h<=1 /\ nilHead q I h /\
 forall l n r,
 exists W' G' n', Rep (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W' G' /\
 cfgS (KE,[],q,I) W l n ([S0]^^(N.to_nat G) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgS (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
 n'+clS (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W'+N.to_nat G'+length (fbVL p g)=
 n+clS (KE,[],q,I) W+N.to_nat G+length (fzWL p Y (NV p+g)).
Proof.
 intros Q H U R W G T.
 destruct (landingC KE [] q I W G T ltac:(lia)) as (X & _ & L & V & E & Run).
 pose proof (v_nil_cases g X I) as A. cbv zeta in A.
 rewrite L in A.
 destruct (A Q ltac:(lia) V ltac:(lia) R) as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Law).
 destruct (head_of Z h _ A1 A2 A0 eq_refl) as [D0 D1]. rewrite A3 in D1.
 exists h. split;[exact A0|]. split;[split;intro;[apply D0|apply D1];lia|].
 eapply (fin_stepC KE [] I W G KE [h] q (nil_value q I) (6*Lp p) (nil_cost q)
    X (fun r => fzW p Y ([S0]^^(NV p+g) *> r)) (fbehindV p g)
    (fzWL p Y (NV p+g)) (fbVL p g) (fun r => fzW_L p Y (NV p+g) r) (fun r => fbehindV_L p g r) Run R).
 exists Z,k,c. split;[intro W0;rewrite W0 in A3;cbn [length] in A3;lia|].
 split;[exact A3|]. split;[cbn [hok];apply Nat.leb_le;exact A0|].
 split;[exact A4|]. split;[exact A5|exact Law].
Qed.
End VWake.

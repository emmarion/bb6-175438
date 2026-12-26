From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e19_can.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any lin3e15_psi lin3e51_wakef lin3e82_word lin3e93_frz lin3e98_frz0 lin3e133_frzb lin3e107_cfold lin3e471_margin lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition nil_cost q := 4*(mf q+1)+32*q+8.
Definition nil_value q I := (-2*I-4+4*p4 q)%Z.
Lemma nil_cases p N g X I :
 1<=p -> N+rl (Tp::T1::fzr p)=8*Lp p+4*p+12 ->
 let q:=length X in
 1<=q -> (8<=Ew X)%Z -> (Eh [] X=I+Z.of_nat (bres I))%Z ->
 (2*Ew X+Z.of_nat (nil_cost q)+4<=8*p4 q)%Z ->
 nil_cost q<=6*Lp p ->
 exists h Z k c, h<=1 /\ okG Z /\ (1<=idx Z)%N /\ length Z=q /\
 (Eh [h] Z+Z.of_nat c=nil_value q I)%Z /\ c<=nil_cost q /\
 forall l n r, cfgK KE [] X l n ([S0]^^(bres I) *> fzB p ([S0]^^(N+g) *> r)) -[tm]->*
 cfgK KE [h] Z l (3*k+n) ([S0]^^(6*Lp p-c) *> fbehind p g r).
Proof.
 intros P E q Q H V U R.
 unfold nil_cost,nil_value,q in *. rewrite p4_eq in U |- *.
 assert (J:mf0 (length X)<=mf (length X)) by (unfold mf0,mf;nia).
 destruct (bres_spec I) as (_ & _ & T).
 destruct (bres I) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (frozen_tE_g0_law_nil p P N g E X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
   intros. apply progress_evstep. apply Run.
 - destruct (frozen_tE_g1_law_nil p P N g E X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
 - destruct (frozen_tE_g2_law_nil p P N g E X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
 - destruct (frozen_tE_g3_law_nil p P N g E X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
Qed.
Definition nilHead q I h :=
 ((Z.of_nat (nil_cost q)<=nil_value q I)%Z -> h=0) /\ ((nil_value q I< -5*Z.of_nat q)%Z -> h=1).
Theorem counted_nil q p I g :
 1<=p -> 1<=q -> (8<=lval [] q I)%Z ->
 (2*lval [] q I+Z.of_nat (nil_cost q)+4<=8*p4 q)%Z ->
 nil_cost q<=6*Lp p ->
 forall W G, Rep (KE,[],q,I) W G ->
 exists h, h<=1 /\ nilHead q I h /\
 forall l n r,
 exists W' G' n', Rep (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W' G' /\
 cfgS (KE,[],q,I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
 n'+clS (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W'+N.to_nat G'+length (fbL p g)=
 n+clS (KE,[],q,I) W+N.to_nat G+length (fzBL p (Nfz p+g)).
Proof.
 intros P Q H U R W G T.
 destruct (landingC KE [] q I W G T ltac:(lia)) as (X & _ & L & V & E & Run).
 pose proof (nil_cases p _ g X I P (frz_room0 p)) as A. cbv zeta in A.
 rewrite L in A.
 destruct (A Q ltac:(lia) V ltac:(lia) R) as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Law).
 destruct (head_of Z h _ A1 A2 A0 eq_refl) as [D0 D1]. rewrite A3 in D1.
 exists h. split;[exact A0|]. split;[split;intro;[apply D0|apply D1];lia|].
 eapply (fin_stepC KE [] I W G KE [h] q (nil_value q I) (6*Lp p) (nil_cost q)
    X (fun r => fzB p ([S0]^^(Nfz p+g) *> r)) (fbehind p g)
    (fzBL p (Nfz p+g)) (fbL p g) (fzB_L p _) (fbehind_L p g) Run R).
 exists Z,k,c. split;[intro W0;rewrite W0 in A3;cbn [length] in A3;lia|].
 split;[exact A3|]. split;[cbn [hok];apply Nat.leb_le;exact A0|].
 split;[exact A4|]. split;[exact A5|exact Law].
Qed.
From L3 Require Import lin3e105_skel lin3e111_marg lin3e93_sweep.
Local Open Scope nat_scope.
Lemma nil_bound q : (Z.of_nat (nil_cost q)+20<=BQ q)%Z.
Proof.
 unfold nil_cost,BQ. cbv zeta. rewrite mf_Z. polys q. rewrite mf_Z in *. lia.
Qed.
Lemma nil_res q I p : 1<=q ->
 bres (nil_value q I-Z.of_nat (6*Lp p))=new_res (bres I).
Proof.
 intro Q. pose proof (LpN_m4 p) as L. rewrite LpN_eq in L.
 unfold nil_value. destruct (bres_spec I) as (d & D & M).
 destruct (bres_spec (-2*I-4+4*p4 q-Z.of_nat (6*Lp p))) as (j & J & H).
 destruct (bres I) as [|[|[|[|b]]]];cbn [new_res Nat.even];lia.
Qed.
Lemma nil_margin q I p m h :
 Mg (KE,[],q,I) m -> (BQ q<=m)%Z -> (BQ q<=frzroom KE p)%Z ->
 h<=1 -> nilHead q I h ->
 (8<=lval [] q I)%Z /\
 (2*lval [] q I+Z.of_nat (nil_cost q)+4<=8*p4 q)%Z /\
 nil_cost q<=6*Lp p /\
 Mg (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) (frzM KE m (frzroom KE p)) /\
 (zl (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z)=2*zl (KE,[]:list nat,q,I))%Z.
Proof.
 intros M B R Hh [H0 H1]. pose proof (nil_bound q) as NB. rewrite head_room in *.
 pose proof (p4_pos q). pose proof (bres_lt I).
 unfold lval,frzM,nil_value in *. cbn [hv isV Mg zl] in *.
 assert (C:(32*Z.of_nat q+28<=BQ q)%Z) by (unfold nil_cost in NB;lia).
 destruct M as [M|M].
 - assert (h=0) by (apply H0;lia). subst h. cbn [Z.of_nat]. repeat split;lia.
 - assert (h=1) by (apply H1;lia). subst h. cbn [Z.of_nat]. repeat split;lia.
Qed.
Lemma nil_pick q I m :
 Mg (KE,[],q,I) m -> (BQ q<=m)%Z ->
 exists h0, h0<=1 /\ nilHead q I h0 /\ forall h, nilHead q I h -> h=h0.
Proof.
 intros M B. pose proof (nil_bound q) as NB. pose proof (p4_pos q).
 unfold nilHead,nil_value. cbn [Mg] in M.
 assert (C:(32*Z.of_nat q+28<=BQ q)%Z) by (unfold nil_cost in NB;lia).
 destruct M as [M|M].
 - exists 0. split;[lia|]. split;[split;intro;lia|]. intros h [H0 _]. apply H0. lia.
 - exists 1. split;[lia|]. split;[split;intro;lia|]. intros h [_ H1]. apply H1. lia.
Qed.

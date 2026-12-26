From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e134_tok lin3e137_cnt lin3e20_zone lin3e221_loop lin3e222_pair lin3e223_cycle lin3e223_place lin3e223_token lin3e224_class lin3e224_rear lin3e308_gate lin3e308_test lin3e326_tokens lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e51_wakef lin3e700_cross lin3e700_space lin3e701_range lin3e705_gate lin3e712_rest lin3e774_residue lin3e775_seed lin3e775_walk lin3e787_after lin3e787_pair lin3e787_stop lin3e83_law lin3e91_chain lin3e92_crossz lin3e92_inv lin3e93_sweep lin3e96_ind lin3f01_enter lin3f01_site lin3f01_trail lin3f15_child lin3m2_ahalf lin3r_rules lin3w45_room lin3w59_price lin3w59_switch.
From L3 Require Import lin3e137_cnt lin3e223_token lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e326_tokens lin3e37_lean.
Local Open Scope Z_scope.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3m2_ahalf lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e223_cycle lin3e224_rear lin3e91_chain lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e787_pair lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e134_tok lin3e137_cnt lin3e222_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e224_rear lin3e308_gate lin3e308_test lin3e326_tokens lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e787_after lin3e92_crossz lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail lin3f01_enter lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex tailAt headFits.
From L3 Require Import lin3f01_site lin3e326_tokens lin3e134_tok lin3w45_room lin3e700_cross lin3e705_gate lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
Definition switchSiteX n q rear dst :=
 let ka:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 let sc:=lin3e775_walk.shortCost (PK ka) (PK ka) (lin3e775_seed.lowStart (PK ka) (remT ka (j+6) (2+S (S d)))) in
 exists g s m Rt,
  let G0:=cycleRear ka j d (lowerGap ka j d (bigToken s m)) in
  let rest:=(Z.of_nat (produced ka j d)-4-sc)%Z in
  (L6K ka<=g)%N /\ (Z.of_N g mod 4=0)%Z /\ (Z.of_N g<=2*p4 (upperP ka))%Z /\
  (sc mod 4=0)%Z /\ (0<=sc)%Z /\ (0<=rest)%Z /\ (rest mod 4=3)%Z /\
  gates ka (20+8*q+8) (S (S (3+2*q))) /\ carryData ka (20+8*q+8) (S (S (3+2*q))) s m /\
  lin3f15_child.rearPrice ka G0 /\ rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 /\
  den Rt 0inf=WOv (2*PK ka+3) *> [S0]^^(Z.to_nat rest) *>
    olderGap ka G0 (den (trailRuns (previousGaps ka q) rear) 0inf) /\
  tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase ka q) (S (tailWait q)) g Rt dst.
Theorem tail_switch_fourX n q rear c :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) d MergeFour ->
 2*(18+4*q)+12<=cntA (S n) false ->
 lin3w59_switch.shortMergeWX ka (j+6) (S (S d)) ->
 pairSite n q rear MergeFour c ->
 exists dst,c -[tm]->+ dst /\ switchSiteX n q rear dst.
Proof.
 intros ka k0 j0 d0 Room Test Cnt Guard (A & s & m & C & Bound & After).
 pose proof Test as Test0.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 change j0 with j in *. change d0 with d in *. clear j0 d0 k0.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 destruct Test as (_ & M2 & E4 & Four & NoPay).
 destruct (produced_room ka j d K M2 E4) as [W4 Wc]. cbv zeta in W4,Wc.
 pose proof (lin3w59_price.produced_res ka j d K M2 E4) as PR.
 assert (W4n:(4100<=produced ka j d)%nat) by lia. clear W4.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (_ & Data & ->).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 4 I0) as (I1 & A4 & X & Ei & Ea).
 set (a:=trailIndex ka (k+4)) in *.
 assert (Ej:j+6=i0K ka+(a-2)) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 set (G0:=cycleRear ka j d w) in *.
 assert (V2:valOKh ka (j+6) (2+S (S d))) by (apply V;lia).
 assert (Ex2:expOK (j+6) (2+S (S (S d)))).
 { unfold largeExp in E. unfold expOK. rewrite J. unfold d. lia. }
 assert (Eo:den (olderRuns ka G0 O) 0inf=olderGap ka G0 (den O 0inf)) by exact (older_runs ka G0 O).
 assert (Ek:fourMore k=k+4) by (unfold fourMore;lia).
 unfold fourthArrival. fold ka. change (firstIndex false k) with j. fold G0. rewrite Ek,<-Eo.
 destruct (Guard (restAt ka false (cntA (S n) false) (k+4) l) (produced ka j d) (olderRuns ka G0 O) W4n ltac:(unfold lin3e774_residue.scale;lia))
   as (g & Rt & Pay & G4 & GU & U2 & S4 & S0 & Rest & Path).
 assert (Cap:(capK ka<=tokJ ka (j+6) (2+S (S d)))%Z) by exact (proj2 Four).
 pose proof (truncated_walk ka (pairBase ka false k+10) a (S (S (S d))) g Rt
    (restAt ka false (cntA (S n) false) (k+4) l) K F ltac:(lia) ltac:(lia)) as Start.
 cbv zeta in Start. rewrite <-Ej in Start.
 replace (S (S (S d))+1) with (2+S (S d)) in Start by lia.
 specialize (Start V2 Cap).
 assert (P160:(2^pK ka<=160*Yq ka (j+6) (2+S (S d)))%Z).
 { pose proof (proj2 (merge_amount ka (j+6) (S (S d)) K V2)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+6) (2+S (S d))) (2^pK ka)) as [L|L];[exfalso;exact (NoPay (M L))|exact L]. }
 pose proof (Yq_j1 ka K (j+6) (2+S (S d)) ltac:(lia)
   ltac:(unfold expZ;unfold expOK in Ex2;lia)) as Y1.
 change (S (2+S (S d))) with (2+S (S (S d))) in Y1.
 assert (P2:(2^pK ka<=160*Yq ka (j+6) (2+S (S (S d))))%Z).
 { assert (Pos:(0<=Yq ka (j+6) (2+S (S d)))%Z).
   { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia. }
   lia. }
 rewrite Ej in Ex2,P2.
 pose proof (head_slack n (k+4) a (S (S (S d))) A4 ltac:(lia) X ltac:(lia) Ex2 P2) as Fits.
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S (S (S d))))%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia. }
 destruct (finish_cross n l (k+4) a (S (S (S d))) g Rt _ A4 ltac:(lia) X ltac:(lia)
    Ex2 Price Fits Pay Start) as (dst & Run & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
 assert (Eh:tailPairs q=k+4) by (unfold tailPairs,k;lia).
 assert (Eb:tailBase ka q=a) by (unfold tailBase,a;fold k;lia).
 assert (Ew:S (tailWait q)=S (S (S d))) by (unfold tailWait,d;lia).
 destruct (lin3w59_price.rear_price_four ka q s m K A C Test0) as (RP & RN).
 cbv zeta in RP,RN. fold k j d w G0 in RP,RN.
 unfold switchSiteX. cbv zeta. fold ka k j d w G0.
 exists g,s,m,Rt.
 set (sc:=lin3e775_walk.shortCost (PK ka) (PK ka) (lin3e775_seed.lowStart (PK ka) (remT ka (j+6) (2+S (S d))))) in *.
 split;[exact Pay|]. split;[exact G4|]. split;[lia|]. split;[exact S4|]. split;[exact (proj1 S0)|].
 split.
 { unfold lin3e774_residue.scale in S0. clear - Wc S0. set (A:=(4^Z.of_nat (PK ka))%Z) in *.
   replace (256*A*A)%Z with (256*(A*A))%Z in Wc by ring. lia. }
 split.
 { pose proof (Z.div_mod sc 4 ltac:(lia)) as D1. rewrite S4 in D1.
   pose proof (Z.div_mod (Z.of_nat (produced ka j d)) 4 ltac:(lia)) as D2. rewrite PR in D2.
   replace (Z.of_nat (produced ka j d)-4-sc)%Z with (3+(Z.of_nat (produced ka j d)/4-1-sc/4)*4)%Z by lia.
   rewrite Z.mod_add by lia. reflexivity. }
 split;[exact A|]. split;[exact C|]. split;[exact RP|]. split;[exact RN|].
 split;[rewrite Rest,Eo;reflexivity|].
 rewrite Eh,Eb,Ew. exact End.
Qed.
Theorem tail_switch_bandX n q rear c :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) d MergeFour ->
 2*(18+4*q)+12<=cntA (S n) false ->
 (421*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+6) (2+S (S d))<=472*4^Z.of_nat (PK ka))%Z ->
 pairSite n q rear MergeFour c ->
 exists dst,c -[tm]->+ dst /\ switchSiteX n q rear dst.
Proof.
 intros ka k j d Room Test Cnt Band Site.
 pose proof Site as (_ & s & m & _ & _ & After).
 destruct (turn_facts n q Room) as (K & J & E & _).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (_ & Data & _).
 pose proof (four_valid _ _ _ E) as V.
 apply (tail_switch_fourX n q rear c Room Test Cnt);[|exact Site].
 apply lin3w59_switch.base_switchWX;[exact K|apply V;lia|exact Data|exact Band].
Qed.

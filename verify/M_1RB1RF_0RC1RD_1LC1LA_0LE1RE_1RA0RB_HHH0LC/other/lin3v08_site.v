From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3e105_skel lin3e126_foldz lin3e134_tok lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e223_token lin3e224_class lin3e308_gate lin3e308_test lin3e326_tokens lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e38_sz lin3e699_guard lin3e700_space lin3e701_range lin3e712_rest lin3e774_residue lin3e787_after lin3e787_pair lin3e787_site lin3e787_stop lin3e787_visit lin3e83_law lin3e91_chain lin3e92_crossz lin3e92_inv lin3e93_sweep lin3e96_ind lin3f01_enter lin3f01_site lin3f01_trail lin3f16_price lin3m2_ahalf lin3r_rules lin3v04_band lin3v07_mpass lin3v07_osite lin3v07_zero lin3v08_short lin3v08_word.
From L3 Require Import lin3e126_foldz lin3e137_cnt lin3e223_token lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e326_tokens lin3e37_lean.
Local Open Scope Z_scope.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e20_zone.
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
From L3 Require Import lin3e91_chain lin3e699_guard lin3e712_rest lin3e787_visit lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e787_pair lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3b1_jump lin3e37_lean lin3e134_tok lin3e137_cnt lin3e223_token lin3e223_place lin3e308_gate lin3e308_test lin3e326_tokens lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e787_after lin3e787_site lin3e92_crossz lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail lin3f01_enter lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex tailAt headFits.
From L3 Require Import lin3f01_site lin3e701_range.
Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
Local Notation bnE := lin3v07_zero.bnE.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bchkG := lin3e126_foldz.bchkG.
Lemma short_price_arith Y XX X P L xt w x sc bn :
 (4096*XX<=Y -> 0<X<=XX -> 3*L=4*X-1 -> 0<=P -> 12*P+4<=4*X ->
 4*Y<=xt-2<=32*Y -> (xt-2) mod 4=3 -> 0<=x<=8*X ->
 w=xt+2-32*L+12*P+4*x ->
 sc mod 4=0 -> 0<=sc<=256*XX+18*P+40 ->
 0<=bn<=171*XX -> bn mod 4=0 ->
 Y<=w-4-sc-bn<=64*Y /\ (w-4-sc-bn) mod 4=3)%Z.
Proof.
 intros U X0 EL P0 PA T1 T3 x0 Ew S4 S0 B0 B4.
 split;[lia|].
 pose proof (Z.div_mod (xt-2) 4 ltac:(lia)) as D1. rewrite T3 in D1.
 pose proof (Z.div_mod sc 4 ltac:(lia)) as D2. rewrite S4 in D2.
 pose proof (Z.div_mod bn 4 ltac:(lia)) as D3. rewrite B4 in D3.
 replace (w-4-sc-bn)%Z with (3+((xt-2)/4-8*L+3*P+x-sc/4-bn/4)*4)%Z by lia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
Definition shortSiteX n q rear dst :=
 let ka:=level n in let k:=18+4*q in let d:=3+2*(q+2) in let p:=2*PK ka+2 in
 exists g rest Rt,
  (L6K ka<=g)%N /\ (p4 (upperP ka)<=Z.of_nat rest)%Z /\
  den Rt 0inf=WOv (2*PK ka+3) *> [S0]^^rest *>
    den (trailRuns (previousGaps ka q) rear) 0inf /\
  tailAt n (Lres (S n) (Fb1R (S n))) (S (S k)) (trailIndex ka (S (S k)))
   (S (S d)) g Rt dst /\
  lin3v07_mpass.shortPrice ka g rest /\ lin3v07_osite.shortPriceO ka g rest /\
  rN (N.of_nat rest-bneedG p)=3 /\ rN (N.of_nat rest-bnE p)=3.
Theorem tail_shortX n q rear c :
 let ka:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 lin3v08_short.shortMergeX ka (j+2) (S d) -> pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ shortSiteX n q rear dst.
Proof.
 intros ka j0 d0 Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 destruct Test as (One & Two & NoPay).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (Data & ->).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 2 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+2) with (S (S k)) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S k))) in *.
 assert (Ej:j+2=i0K ka+(a-2)) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V2:valOKh ka (j+2) (2+S d)) by (apply V;lia).
 assert (Ex:expOK (j+2) (2+S d)) by (exact (valOKh_exp ka K _ _ V2)).
 assert (Ex2:expOK (j+2) (2+S (S d))).
 { unfold largeExp in E. unfold expOK. rewrite J. unfold d. lia. }
 destruct (Guard (restAt ka false (cntA (S n) false) (S (S k)) l) w O Bound)
   as (g & sc & Rt & Pay & G4 & GU & S4 & S0 & RestLo & Up & H & Path).
 assert (Cap:(capK ka<=tokJ ka (j+2) (2+S d))%Z) by exact (proj2 Two).
 pose proof (truncated_walk ka (pairBase ka false k+10) a (S (S d)) g Rt
    (restAt ka false (cntA (S n) false) (S (S k)) l) K F ltac:(lia) ltac:(lia)) as Start.
 cbv zeta in Start. rewrite <-Ej in Start.
 replace (S (S d)+1) with (2+S d) in Start by lia.
 specialize (Start V2 Cap).
 assert (P160:(2^pK ka<=160*Yq ka (j+2) (2+S d))%Z).
 { pose proof (proj2 (merge_amount ka (j+2) (S d) K V2)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+2) (2+S d)) (2^pK ka)) as [L|L];[exfalso;exact (NoPay (M L))|exact L]. }
 pose proof (Yq_j1 ka K (j+2) (2+S d) ltac:(lia)
   ltac:(unfold expZ;unfold expOK in Ex2;lia)) as Y1.
 change (S (2+S d)) with (2+S (S d)) in Y1.
 assert (P2:(2^pK ka<=160*Yq ka (j+2) (2+S (S d)))%Z).
 { assert (Pos:(0<=Yq ka (j+2) (2+S d))%Z).
   { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia. }
   lia. }
 rewrite Ej in Ex2,P2.
 pose proof (head_slack n (S (S k)) a (S (S d)) A4 ltac:(lia) X ltac:(lia) Ex2 P2) as Fits.
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S (S d)))%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia. }
 destruct (finish_cross n l (S (S k)) a (S (S d)) g Rt _ A4 ltac:(lia) X ltac:(lia)
    Ex2 Price Fits Pay Start) as (dst & Run & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 destruct (lin3f16_price.carried_token ka _ _ s m K A C) as ((T1 & T2) & T3).
 pose proof (lin3f16_price.enabled_rem ka j d K One) as X0. cbv zeta in X0.
 pose proof (lin3e38_sz.regP ka K) as R.
 pose proof (lin3e38_sz.L_A _ R) as EL. pose proof (lin3e38_sz.n_A _ R) as NA.
 pose proof (lin3e38_sz.A_big _ R) as AB.
 destruct (lin3v08_word.short_word_cost ka K) as (W1 & W2 & W3 & W4 & W5). cbv zeta in W2,W4.
 unfold lin3e774_residue.scale in S0,Up.
 set (Y:=p4 (upperP ka)) in *. set (Av:=(4^Z.of_nat (PK ka))%Z) in *.
 set (XX:=(Av*Av)%Z) in *.
 assert (AX:(0<Av<=XX)%Z) by (unfold XX;(clear - A4 AB Av Bound EL NA RestLo S0 S4 Up W4 W5 X0 XX Y a d j ka w; nia)).
 set (p:=2*PK ka+2) in *.
 set (xt:=Z.of_N (bigToken s m)) in *.
 assert (Ew:(Z.of_nat w=xt+2-32*Z.of_N (LpN (PK ka))+12*Z.of_nat (PK ka)+4*remT ka j (2+d))%Z).
 { unfold w,lowerGap. fold xt. unfold w,lowerGap in Bound. fold xt in Bound.
   assert (0<Y)%Z by (unfold Y;rewrite p4_eq;apply Z.pow_pos_nonneg;lia). lia. }
 destruct (short_price_arith Y XX Av (Z.of_nat (PK ka)) _ xt _ _ sc (Z.of_N (bneedG p))
   Up AX EL ltac:(lia) NA (conj T1 T2) T3 X0 Ew S4 S0 ltac:(lia) W3) as (Q1 & Q2).
 destruct (short_price_arith Y XX Av (Z.of_nat (PK ka)) _ xt _ _ sc (Z.of_N (bnE p))
   Up AX EL ltac:(lia) NA (conj T1 T2) T3 X0 Ew S4 S0 W4 W5) as (Q3 & Q4).
 set (rest:=Z.to_nat (Z.of_nat w-4-sc)) in *.
 assert (Er:(Z.of_nat rest=Z.of_nat w-4-sc)%Z) by (unfold rest;lia).
 assert (E1:(Z.of_N (N.of_nat rest-bneedG p)=Z.of_nat w-4-sc-Z.of_N (bneedG p))%Z) by lia.
 assert (E2:(Z.of_N (N.of_nat rest-bnE p)=Z.of_nat w-4-sc-Z.of_N (bnE p))%Z) by lia.
 assert (Rg:rN g=0).
 { unfold rN. assert (E0:(g mod 4=0)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod. exact G4. }
   rewrite E0. reflexivity. }
 unfold shortSiteX. cbv zeta. fold ka. fold k d p.
 exists g,rest,Rt.
 split;[exact Pay|]. split;[fold Y;lia|]. split;[exact H|]. split;[exact End|].
 split.
 { unfold lin3v07_mpass.shortPrice. cbv zeta. fold p Y. split;[rewrite Rg;reflexivity|]. split;[exact GU|]. split;[|rewrite E1;exact Q1].
   unfold bchkG. rewrite W1. rewrite (proj2 (Nat.leb_le 3 p)) by (pose proof (proj1 R);unfold p;lia).
   rewrite (proj2 (N.leb_le _ _)) by lia. reflexivity. }
 split.
 { unfold lin3v07_osite.shortPriceO. cbv zeta. fold p Y. split;[exact Rg|]. split;[exact GU|]. split;[lia|rewrite E2;exact Q3]. }
 split;apply Nat2Z.inj;unfold rN;rewrite N_nat_Z,N2Z.inj_mod;change (Z.of_N 4) with 4%Z;
  change (Z.of_nat 3) with 3%Z;[rewrite E1;exact Q2|rewrite E2;exact Q4].
Qed.
Theorem tail_short_baseX n q rear c :
 let ka:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 (360*4^Z.of_nat (PK ka)<15*deficit ka (j+2) (2+S d)<=412*4^Z.of_nat (PK ka))%Z ->
 pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ shortSiteX n q rear dst.
Proof.
 intros ka j d Room Test Band Site.
 apply (tail_shortX n q rear c Room Test);[|exact Site].
 destruct (turn_facts n q Room) as (K & J & E & _). fold ka in K,J,E.
 pose proof (four_valid _ _ _ E) as V. fold j d in V.
 assert (V2:valOKh ka (j+2) (2+S d)) by (apply V;lia).
 apply (lin3v08_short.base_shortX ka (j+2) (S d) K V2);[|exact Band].
 destruct Site as (_ & s & m & _ & _ & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 exact (proj1 After).
Qed.
Theorem site_short_baseX n U c :
 let k:=level n in let q:=lastTurn k in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 7<=k -> chooseStop k q=MergeTwo ->
 (360*4^Z.of_nat (PK k)<15*deficit k (j+2) (2+S d)<=412*4^Z.of_nat (PK k))%Z ->
 siteAt n U c ->
 exists dst,c -[tm]->* dst /\ shortSiteX n q (lastRear k U) dst.
Proof.
 intros k q j d K Stop Band (_ & _ & Test & Site).
 fold k q in Test,Site. rewrite Stop in Test,Site. cbn [selected] in Site.
 exact (tail_short_baseX n q _ c (room_to_cross n K) Test Band Site).
Qed.
Theorem site_short_bandX n U c :
 let k:=level n in let q:=lastTurn k in
 7<=k -> lin3v04_band.shortBand k q -> siteAt n U c ->
 exists dst,c -[tm]->* dst /\ shortSiteX n q (lastRear k U) dst.
Proof.
 intros k q K B Site.
 exact (site_short_baseX n U c K (lin3v04_band.short_stop _ _ B) (lin3v04_band.short_deficit k K B) Site).
Qed.

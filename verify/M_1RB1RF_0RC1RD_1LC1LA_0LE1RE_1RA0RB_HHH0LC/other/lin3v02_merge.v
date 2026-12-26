From BusyCoq Require Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3d25_train lin3e108_l1s lin3e137_cnt lin3e20_zone lin3e212_merge lin3e213_contact lin3e213_pair lin3e213_train lin3e216_room lin3e220_boundary lin3e220_branches lin3e220_choice lin3e220_merge lin3e221_blocks lin3e221_full lin3e221_loop lin3e221_place lin3e223_place lin3e223_token lin3e308_gate lin3e308_test lin3e326_convert lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e448_cross lin3e450_end lin3e450_trail lin3e51_wake lin3e700_space lin3e712_rest lin3e787_after lin3e787_pair lin3e787_stop lin3e83_law lin3e91_chain lin3e92_inv lin3e93_sweep lin3e96_ind lin3e9_inv lin3f01_enter lin3f01_site lin3f01_trail lin3m2_ahalf lin3r_round lin3r_rules.
From L3 Require Import lin3e51_wake lin3e213_contact lin3e213_train lin3e216_room lin3e220_boundary lin3e220_branches lin3e137_cnt lin3e223_token lin3e221_blocks lin3e221_place lin3e221_full lin3e212_merge lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e108_l1s lin3e37_lean lin3e213_pair lin3e220_choice lin3e220_merge lin3e326_convert lin3e448_cross lin3e450_end.
Local Open Scope Z_scope.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d25_train lin3m2_ahalf lin3e9_inv lin3e20_zone.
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
From L3 Require Import lin3e91_chain lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e221_blocks lin3e787_stop lin3e787_pair lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3b1_jump lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e212_merge lin3e213_pair lin3e221_place lin3e220_choice lin3e221_full lin3e223_token lin3e223_place lin3e221_blocks lin3e308_gate lin3e308_test lin3e326_convert lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e448_cross lin3e450_end lin3e450_trail lin3e700_space lin3e787_after lin3e96_ind lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail lin3f01_enter lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex tailAt headFits.
From L3 Require Import lin3e450_end lin3e450_trail lin3f01_site.
Local Open Scope nat_scope.
Definition fullMerge ka i t :=
 forall l w r, 4100<=w -> exists rho m,
  (rho<LpN (sizeM ka))%N /\
  Z.of_N (demand (PK ka) rho)=billM ka i (2+t) /\
  (3*Z.of_N rho+Z.of_N m+3=gainM ka i (2+t))%Z /\
  (billM ka i (2+t)<4*p4 (sizeM ka))%Z /\
  before_merge ka i t w l r -[tm]->+ mergedM ka l (blocks ka i t) w r rho m.
Theorem full_choice ka i j rho m w l Xs p r :
 (rho<LpN (sizeM ka))%N -> Z.of_N (demand (PK ka) rho)=billM ka i j ->
 (3*Z.of_N rho+Z.of_N m+3=gainM ka i j)%Z -> 4<=w ->
 let q:=sizeM ka in let d:=signedM ka i j w in let B:=massM ka rho m w in
 let X:=ls l (btoks Xs) in let c:=endAt q p d B X r in
 mergedM ka l Xs w (trainR (dts p) r) rho m -[tm]->* c /\
 ((billM ka i j+4<=Z.of_nat w)%Z <-> atJ q d=0%N) /\
 ((d+Z.of_nat (cOv q)<=0)%Z ->
    Z.of_nat (residueM ka i j w)=(-d-Z.of_nat (cOv q))%Z /\
    c -[tm]->+ released q p d (countM ka i j) l Xs r).
Proof.
 intros I D G W q d B X c.
 assert (J:(rho<=maxSN (evenF q))%N) by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 assert (E:debt q rho (w-4)=d).
 { unfold debt,d,signedM,q,evenF,sizeM,demand in *. lia. }
 pose proof (signed_contact q rho (N.to_nat m) (w-4) p X r J) as P.
 cbv zeta in P. rewrite E in P. fold B in P. destruct P as (U & H).
 split;[exact U|].
 destruct (select_contact _ _ _ _ _ _ _ H) as (A & A0 & _).
 split;[unfold d,signedM in *;lia|].
 intro Z0. pose proof (full_pair q p d B l Xs r c H Z0) as V.
 cbv zeta in V. replace (B-(cellsFN (evenF q) 0+Z.to_nat (-d))) with (countM ka i j) in V.
 - exact V.
 - unfold B,massM. fold q. rewrite (count_zero _ _ _ _ _ J E ltac:(lia)).
   unfold countM. lia.
Qed.
Theorem full_overflow ka i t w l r :
 let q:=sizeM ka in let j:=2+t in let z:=upperP ka in
 3<=ka -> fullMerge ka i t -> arrival_data ka i t ->
 (2*p4 z<=Z.of_nat w)%Z ->
 atJ q (signedM ka i j w)=0%N /\
 (p4 z<=Z.of_nat (residueM ka i j w))%Z /\
 sufficient ka (countM ka i j) /\
 before_merge ka i t w l r -[tm]->+ after_wide ka i t w l r.
Proof.
 intros q j z K F (Y & _) W.
 assert (N0:5<=q) by (unfold q,sizeM,PEof,PK;lia).
 assert (Z0:S (S q)<=z) by (unfold z;rewrite (proj1 (sizes_upper ka));unfold q in *;lia).
 pose proof (compare_p4 6 z ltac:(lia)) as L. change (4096<=p4 z)%Z in L.
 pose proof (compare_p4 (S (S q)) z Z0) as L2. rewrite !fourS in L2.
 assert (W0:4100<=w) by (clear -L W;lia).
 destruct (F l w r W0) as (rho & m & I & D & G & Hi & R).
 pose proof (proj1 (cOv_spec (sizeM ka))) as Cv. fold q in Cv,Hi.
 assert (A:(signedM ka i j w+Z.of_nat (cOv q)<= -p4 z)%Z).
 { unfold signedM. fold j. unfold j. lia. }
 destruct (full_choice ka i j rho m w l (blocks ka i t) 0 r I D G ltac:(lia))
   as (Q & Zero & T).
 destruct (T ltac:(unfold q in A;clear -A L;lia)) as [B X].
 split;[apply Zero;unfold signedM in A;lia|]. split;[fold q in B;lia|].
 split;[exact (carry_funds ka i j K Y)|].
 exact (progress_trans _ _ _ _ R (evstep_progress_trans _ _ _ _ Q X)).
Qed.
Theorem full_truncated ka nn a i t w l R :
 3<=ka -> fitsK ka nn -> 4<=a<=nn -> i=i0K ka+(a-2) -> 1<=t ->
 valOKh ka i (2+t) -> enables ka i t -> fullMerge ka i t ->
 arrival_data ka i t -> (2*p4 (upperP ka)<=Z.of_nat w)%Z ->
 let g:=N.of_nat (countM ka i (2+t)+3) in
 (L6K ka<=g)%N /\ (p4 (upperP ka)<=Z.of_nat (residueM ka i (2+t) w))%Z /\
 exists Rt, frozenM ka i t w (den R 0inf)=den Rt 0inf /\
 before_merge ka i t w l (den R 0inf) -[tm]->+ after_wide ka i t w l (den R 0inf) /\
 TrL ka a t g [] Rt l (after_wide ka i t w l (den R 0inf)).
Proof.
 intros K F A I T V E B D W g.
 destruct (full_overflow ka i t w l (den R 0inf) K B D W) as (_ & Pay & S & P).
 destruct (wide_change ka nn a i t w l R K F A I T V E S) as (Rt & H & End).
 split;[exact (ample_trail _ _ K S)|]. split;[exact Pay|].
 exists Rt. exact (conj H (conj P End)).
Qed.
Theorem tail_merge_full n q rear c :
 let ka:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 fullMerge ka (j+2) (S d) -> pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear MergeTwo dst.
Proof.
 intros ka j0 d0 Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 destruct Test as (_ & Two & NoPay).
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
 destruct (full_truncated ka (pairBase ka false k+10) a (j+2) (S d) w
    (restAt ka false (cntA (S n) false) (S (S k)) l) O K F ltac:(lia) Ej ltac:(lia)
    V2 Two Guard Data Bound) as (Pay & _ & Rt & H & Path & Start).
 assert (P160:(2^pK ka<=160*Yq ka (j+2) (2+S d))%Z).
 { pose proof (proj2 (merge_amount ka (j+2) (S d) K V2)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+2) (2+S d)) (2^pK ka)) as [L|L];[exfalso;exact (NoPay (M L))|exact L]. }
 rewrite Ej in Ex,P160.
 pose proof (head_slack n (S (S k)) a (S d) A4 ltac:(lia) X ltac:(lia) Ex P160) as Fits.
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S d))%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia. }
 destruct (finish_cross n l (S (S k)) a (S d) _ Rt _ A4 ltac:(lia) X ltac:(lia) Ex Price Fits Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exists (S (S k)),a,(S d). eexists. exists Rt. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;try reflexivity. symmetry. exact H.
Qed.

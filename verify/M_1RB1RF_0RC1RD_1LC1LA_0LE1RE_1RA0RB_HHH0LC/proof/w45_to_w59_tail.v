(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret d31_to_e16_pi e105_to_e107_skel e105_to_e707_train e115_to_e362_gate e17_to_f74_low
 e184_to_e227_upper e20_to_ex5_tie e213_to_e221_partial e222_to_e364_carry e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge e308_factor_to_test
 e30_to_e40_chk e33_to_e115_p10 e39_to_w08_pow e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e650_to_xv4_visit e74_to_e196_spill e775_law_to_law
 e775_to_xu2_fall e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor f14_to_v04_gain f15_to_w59_price m1_to_m2_reent.
From L3 Require lin3w59_switch.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3w45_room.
Import lin3e222_guard lin3e222_pair lin3e221_blocks lin3e221_full lin3e92_crossz lin3e92_inv lin3e35_wok lin3e35_kap lin3e38_lvk lin3e37_lean
 lin3e9_inv lin3e9_unit lin3e11_inv lin3e707_token lin3f14_gap.
Local Open Scope Z_scope.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e38_lvl.PL.
Theorem produced_room ka i t :
 (3<=ka)%nat -> mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 let g:=Z.of_nat (produced ka i t) in let A:=4^Z.of_nat (PK ka) in
 4100<=g /\ 256*A*A+18*Z.of_nat (PK ka)+44<=g.
Proof.
 intros K ((V & C) & Vh & _) (U & D). cbv zeta.
 pose proof (computed_gap ka i t K (conj V C) (conj U D)) as W. unfold cycleGap in W.
 change (valOK ka (i+2) (S (2+t))) in V.
 destruct (remT_range ka K (i+2) (S (2+t)) (Nat.le_trans 2 (2+t) (S (2+t)) ltac:(lia) ltac:(lia))
   ltac:(unfold expOK,valOK in *;lia) C) as (A1 & A2).
 destruct (remT_range ka K (i+4) (2+S t) ltac:(lia)
   ltac:(unfold expOK,valOK in *;lia) D) as (B1 & B2).
 change (2+S t)%nat with (S (2+t)) in *.
 pose proof (remT_resH ka K (i+2) (S (2+t)) ltac:(lia) Vh) as Rs.
 pose proof (clK_m4 ka K) as Cm.
 assert (X1:remT ka (i+2) (S (2+t)) mod 4=1).
 { pose proof (Z.div_mod (remT ka (i+2) (S (2+t))) (mZ (hK ka)) ltac:(pose proof (mZ_pos (hK ka));lia)) as Dm.
   rewrite Rs in Dm. unfold mZ in Dm. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc in Dm by (clear - A2 B2; lia).
   clear - Cm Dm. lia. }
 destruct (gap_constant ka K) as ((G1 & G2) & G3).
 pose proof (AP_top (PK ka) ltac:(unfold PK;(clear - A1 A2 B2 Cm Rs; lia))) as T.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in T,A2,B2 by (clear - A2 B2; lia).
 pose proof (p4_lin (PK ka) ltac:(pose proof (proj1 (large_scale ka K));unfold PK;(clear - A2 B2 H; lia))) as Lin.
 rewrite W.
 set (x:=remT ka (i+2) (S (2+t))) in *. set (y:=remT ka (i+4) (S (2+t))) in *.
 set (c:=OGK ka-4-KKv ka-UKKv ka) in *.
 replace ((AvK ka+1)*x+OGK ka-4-KKv ka+4*y-UKKv ka) with (128*(4^Z.of_nat (PK ka)*x)+x+4*y+c) by (unfold c;ring).
 unfold RloN in *.
 set (A:=4^Z.of_nat (PK ka)) in *. set (P:=Z.of_nat (PK ka)) in *.
 assert (P0:5<=P) by (pose proof (proj1 (large_scale ka K));unfold P,PK;(clear - A A2 B2 H x y; lia)).
 clearbody A P x y c. clear W Rs Cm V C U D Vh.
 assert (A0:500<=A) by lia.
 assert (X0:1<=x) by (clear -X1 A1;lia).
 assert (Ax:A<=A*x) by (clear - A0 X0;nia).
 assert (PA:100*P<=A) by (clear - A0 P0 Lin;nia).
 assert (AB:100*A<=A*A) by (clear - A0;nia).
 assert (Y0:0<=y) by (clear -B1;lia).
 assert (Xn:0<=x) by lia.
 replace (256*A*A) with (256*(A*A)) by ring.
 set (AA:=A*A) in *. set (Axv:=A*x) in *. clearbody AA Axv. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e38_lvl.PL.
End lin3w45_room.

Module lin3w59_tail.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3m2_ahalf lin3e20_zone lin3e712_rest lin3e37_lean lin3e137_cnt lin3e222_pair lin3e223_token
 lin3e223_cycle lin3e223_place lin3e224_rear lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap
 lin3e700_space lin3e787_after lin3e92_crossz lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail lin3f01_enter
 lin3f01_site lin3e326_tokens lin3e134_tok lin3w45_room lin3e700_cross lin3e705_gate lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
Local Opaque upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt
 headFits.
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
 assert (Ej:j+6=i0K ka+(a-2)) by (clear - A4 Ei a j k ka;lia).
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 set (G0:=cycleRear ka j d w) in *.
 assert (V2:valOKh ka (j+6) (2+S (S d))) by (apply V;(clear - d j;lia)).
 assert (Ex2:expOK (j+6) (2+S (S (S d)))).
 { unfold largeExp in E. unfold expOK. rewrite J. unfold d. clear - A4 a;lia. }
 assert (Eo:den (olderRuns ka G0 O) 0inf=olderGap ka G0 (den O 0inf)) by exact (older_runs ka G0 O).
 assert (Ek:fourMore k=k+4) by (unfold fourMore;(clear - k;lia)).
 unfold fourthArrival. fold ka. change (firstIndex false k) with j. fold G0. rewrite Ek,<-Eo.
 destruct (Guard (restAt ka false (cntA (S n) false) (k+4) l) (produced ka j d) (olderRuns ka G0 O) W4n ltac:(unfold lin3e774_residue.scale;(clear - Wc d j ka; lia)))
   as (g & Rt & Pay & G4 & GU & U2 & S4 & S0 & Rest & Path).
 assert (Cap:(capK ka<=tokJ ka (j+6) (2+S (S d)))%Z) by exact (proj2 Four).
 pose proof (truncated_walk ka (pairBase ka false k+10) a (S (S (S d))) g Rt
    (restAt ka false (cntA (S n) false) (k+4) l) K F ltac:((clear - A4 Ea a k ka; lia)) ltac:((clear - d; lia))) as Start.
 cbv zeta in Start. rewrite <-Ej in Start.
 replace (S (S (S d))+1) with (2+S (S d)) in Start by (clear - d; lia).
 specialize (Start V2 Cap).
 assert (P160:(2^pK ka<=160*Yq ka (j+6) (2+S (S d)))%Z).
 { pose proof (proj2 (merge_amount ka (j+6) (S (S d)) K V2)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+6) (2+S (S d))) (2^pK ka)) as [L|L];[exfalso;exact (NoPay (M L))|exact L]. }
 pose proof (Yq_j1 ka K (j+6) (2+S (S d)) ltac:((clear - d; lia))
   ltac:(unfold expZ;unfold expOK in Ex2;(clear - A4 J a d j; lia))) as Y1.
 change (S (2+S (S d))) with (2+S (S (S d))) in Y1.
 assert (P2:(2^pK ka<=160*Yq ka (j+6) (2+S (S (S d))))%Z).
 { assert (Pos:(0<=Yq ka (j+6) (2+S (S d)))%Z).
   { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:((clear; lia)) ltac:(unfold pK;(clear - ka; lia))). clear - A4 H P160 Y1 a d j ka;lia. }
   clear - A4 P160 Y1 a d j ka;lia. }
 rewrite Ej in Ex2,P2.
 pose proof (head_slack n (k+4) a (S (S (S d))) A4 ltac:((clear - d; lia)) X ltac:((clear - Cnt k; lia)) Ex2 P2) as Fits.
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S (S (S d))))%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:((clear; lia)) ltac:(unfold pK;(clear - ka; lia))). clear - A4 H P2 a d ka;lia. }
 destruct (finish_cross n l (k+4) a (S (S (S d))) g Rt _ A4 ltac:((clear - d; lia)) X ltac:((clear - Cnt k; lia))
    Ex2 Price Fits Pay Start) as (dst & Run & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
 assert (Eh:tailPairs q=k+4) by (unfold tailPairs,k;(clear;lia)).
 assert (Eb:tailBase ka q=a) by (unfold tailBase,a;fold k;(clear - A4 Ea a k ka;lia)).
 assert (Ew:S (tailWait q)=S (S (S d))) by (unfold tailWait,d;(clear;lia)).
 destruct (lin3w59_price.rear_price_four ka q s m K A C Test0) as (RP & RN).
 cbv zeta in RP,RN. fold k j d w G0 in RP,RN.
 unfold switchSiteX. cbv zeta. fold ka k j d w G0.
 exists g,s,m,Rt.
 set (sc:=lin3e775_walk.shortCost (PK ka) (PK ka) (lin3e775_seed.lowStart (PK ka) (remT ka (j+6) (2+S (S d))))) in *.
 split;[exact Pay|]. split;[exact G4|]. split;[(clear - A4 G4 GU U2 a ka;lia)|]. split;[exact S4|]. split;[exact (proj1 S0)|].
 split.
 { unfold lin3e774_residue.scale in S0. clear - Wc S0. set (A:=(4^Z.of_nat (PK ka))%Z) in *.
   replace (256*A*A)%Z with (256*(A*A))%Z in Wc by ring. lia. }
 split.
 { pose proof (Z.div_mod sc 4 ltac:(clear;lia)) as D1. rewrite S4 in D1.
   pose proof (Z.div_mod (Z.of_nat (produced ka j d)) 4 ltac:(clear;lia)) as D2. rewrite PR in D2.
   replace (Z.of_nat (produced ka j d)-4-sc)%Z with (3+(Z.of_nat (produced ka j d)/4-1-sc/4)*4)%Z by (clear - A4 D1 PR a d j ka sc;lia).
   rewrite Z.mod_add by (clear;lia). reflexivity. }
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
End lin3w59_tail.

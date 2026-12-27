(* 15 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e115_to_e362_gate
 e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e227_to_e335_child
 e232_to_e493_land e239_to_e506_start e259_to_i38_budget e318_to_e675_turn e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law e39_to_e365_tight
 e445_to_i49_final e448_to_f23_slots e477_to_f03_head e491_to_e706_join e499_to_e512_hit e51_to_e111_item e51_to_e93_frz e565_to_exv_law
 e585_to_e684_depth e648_to_x93_return e674_to_i47_put e678_to_e716_rear e703_balance_to_balance e708_to_x04_series e714_to_x04_gap
 e724_to_f80_f23_bottom e725_space_to_space e735_band_to_full e741_to_v11_wordall e74_to_e196_spill e77_to_perf_ta e83_to_e89_tokj e84_to_e714_step
 e84_to_zq_form f11_to_f80_f12_child f14_to_v16_word f15_to_w59_price f17_to_h93_rows h94_to_x28_fser.
From L3 Require lin3i39_series.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e734_frozen.
Import lin3e20_zone lin3e39_sz lin3e51_vbf lin3e51_sweepv lin3e107_sweep lin3e707_cost lin3e714_reserve lin3e714_train lin3e723_word lin3e723_train
 lin3e723_intro lin3e727_six lin3e734_hold lin3e734_train lin3e93_sweep.
Local Opaque p4 lin3e111_marg.BQ vfrzX vmk vend.
Definition beforeB r P q := margin r (p4 (Pnx P)) KV 1 q 1.
Theorem variable_B r P q s g :
 (1<=r)%Z -> ChSz P -> wideEnough P q -> priceB P g -> beforeB r P q s ->
 exists a,vobjX s (OB (2*P+3) g)=Some a /\ funding r true (Pnx P) (q+PEof P) (residueB P g) a.
Proof.
 intros Pos Word W Band H.
 assert (XY:pX s (2*P+3)=2*P+2 /\ bnX s (2*P+3)=frozenCost P).
 { destruct s as [[[j Hd] y] I]. destruct H as [(-> & _) _].
   cbn [pX bnX kOf isV]. split;[lia|reflexivity]. }
 destruct XY as [X Y].
 destruct (upper_cost _ _ W) as ([L U] & C).
 pose proof W as (M & Q & D).
 assert (A:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ A) as F.
 pose proof (room_frozen P M) as T.
 unfold priceB in Band.
 assert (Check:bchkV (2*P+3) g=true) by (apply size_check;[exact Word|unfold frozenCost in Band;lia]).
 destruct (variable_frozen r _ q (2*P+3) s g Pos F Q ltac:(lia) ltac:(lia) Check H) as (v & E & J).
 destruct (variable_train r P q v Pos W J) as (u & R & G).
 pose proof (small_cost (2*P+1) (q+(2*P+2)) ltac:(lia) D) as B.
 destruct (variable_false r _ (q+(2*P+2)) u (g-frozenCost P)%N Pos F ltac:(lia) (Z.le_trans _ _ _ B U)
   ltac:(lia) G) as (a & Z0 & K).
 exists a. split.
 - cbn [vobjX]. rewrite E,X,Y,R. exact Z0.
 - replace (q+PEof P) with (q+(2*P+2)+2) by (unfold PEof;lia). exact K.
Qed.
End lin3e734_frozen.

Module lin3h97_link.
Import lin3b2_rle lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e714_reserve lin3e715_saved lin3e39_sz lin3e77_real lin3e17_ret lin3e257_budget
 lin3e722_place lin3e723_intro lin3f27_link lin3e93_sweep.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Definition sH fr := match fr with F1=>0 | _=>1 end.
Definition frontS mg P fr q s := margin mg (p4 P) (fK fr) (sH fr) q 3 s.
Lemma frozen_view P g T :
 den (runsB P (Some g) T) 0inf=objsV [OB (2*P+3) g] (den T 0inf).
Proof.
 unfold runsB. rewrite sRuns_den. cbn [den].
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia. reflexivity.
Qed.
Definition pairOK P y g := priceA P y /\ priceB P g /\ ChSz P /\ residueB P g=3.
Definition botGuardS P fr (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,None => taggedGap (Pnx P) G
 | Some y,Some g => fr=FE /\ G=sixGap P /\ pairOK P y g
 | _,_ => False
 end.
End lin3h97_link.

Module lin3h97_row.
Import lin3e41_tow lin3e695_drop.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Definition rowOK (d:ldat) (r:Z) (u0:nat) :=
 128<=dP d /\ linedUp d /\ lin3f27_link.paidOK d r u0 /\ lin3f27_link.midOK d r u0 /\ lin3f27_link.leanOK d r u0.
End lin3h97_row.

Module lin3f26_generic.
Import lin3e0_fastphi lin3e9_unit lin3e41_tow lin3e111_marg lin3e227_upper lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop lin3e714_train
 lin3e715_saved lin3e717_paid lin3e594_prefix lin3e716_iter lin3e695_drop lin3e725_tag lin3e93_sweep.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Section Row.
Variables (d:ldat) (r:Z).
Definition row_guards u m t :=
 forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 0<h /\ h+2<=z /\ canKeep d r v z /\ pricesFit d r v z.
Lemma row_remaining u m j :
 let gs:=skipn j (passGaps d r u m) in
 pricesFit d r u m -> length gs=m-j /\ Forall (taggedGap (dP d)) gs.
Proof.
 intros gs [L G]. split;[unfold gs;now rewrite length_skipn,L|].
 rewrite <-(firstn_skipn j _) in G. apply Forall_app in G. exact (proj2 G).
Qed.
End Row.
End lin3f26_generic.

Module lin3h97_scan.
Import lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e716_iter lin3e725_tag.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Definition guardsW (d:ldat) (r:Z) u m t :=
 forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 0<h /\ canKeep d r v z /\ pricesFit d r v z /\
 (h+2<=z \/ (h<z /\ (tollL (dP d)<=valueAt d r v h)%Z)).
Lemma guards_weak d r u m t : lin3f26_generic.row_guards d r u m t -> guardsW d r u m t.
Proof. intros G a A. destruct (G a A) as (H & J & K & F). exact (conj H (conj K (conj F (or_introl J)))). Qed.
Lemma savedW_le d r u m t : guardsW d r u m t -> savedCount d r u m t<=m.
Proof.
 intro Can. induction t as [|t IH0];[exact (le_n _)|].
 pose proof (proj2 (proj2 (proj2 (Can t ltac:(lia))))) as V.
 specialize (IH0 (fun a X=>Can a ltac:(lia))). cbn [savedCount]. cbv zeta in V. lia.
Qed.
End lin3h97_scan.

Module lin3i42_link.
Import lin3e20_zone lin3e41_tow lin3e525_tick lin3e714_reserve lin3e716_iter lin3e725_tag lin3f16_older lin3f17_row lin3e39_sz lin3e257_budget
 lin3e105_skel lin3f10_guard lin3e722_place lin3e723_intro lin3e707_cost lin3f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3e93_sweep
 lin3e714_train lin3e715_saved.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Definition gfront := (front*nat)%type.
Definition stateG mg P (f:gfront) q s := margin mg (p4 P) (fK (fst f)) (sH (fst f)) q (snd f) s.
Definition gapsG (f:gfront) (c:nat) : gfront :=
 match c with
 | 0=>f
 | S c'=>match fst f with
         | FV=>if Nat.eqb (snd f) 3 then (FE,3) else match c' with 0=>(F1,5) | S _=>(F1,3) end
         | fr=>(fr,3)
         end
 end.
Definition gapsOKG (f:gfront) (c:nat) :=
 match c,fst f with S _,FV=>snd f=3 \/ snd f=1 | _,_=>True end.
Definition gapAdjG (f:gfront) (c:nat) := match c,fst f with S _,FV=>1 | _,_=>0 end.
Lemma gaps_G mg P f gs q s :
 rOK mg -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 gapsOKG f (length gs) -> stateG mg P f q s ->
 exists e,vtrain s gs=Some e /\ stateG mg P (gapsG f (length gs)) (q+length gs-gapAdjG f (length gs)) e.
Proof.
 intros R0 L T Q Lim Ok H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct f as [fr b]. unfold stateG in *. cbn [fst snd] in *.
 destruct gs as [|g gs].
 - exists s. cbn [length gapsG gapAdjG]. replace (q+0-0) with q by lia. split;[reflexivity|exact H].
 - inversion T as [|? ? [X Gr] T1];subst. cbn [length] in *.
   pose proof (big_price P L) as Y. pose proof (small_cost P q L ltac:(unfold limit in Lim;lia)) as D.
   assert (Any:forall k h,k<>KV -> margin mg (p4 P) k h q b s ->
     exists e,vtrain s (g::gs)=Some e /\ margin mg (p4 P) k h (q+S (length gs)) 3 e).
   { intros k h J M.
     destruct (scale_marker mg P k h q b s g R1 L ltac:(lia) J M X) as (a & E & A). rewrite Gr in A.
     destruct (tagged_train mg P k h gs R1 L J T1 (S q) a ltac:(lia) ltac:(lia) A) as (e & V & W).
     exists e. cbn [vtrain]. rewrite E. split;[exact V|].
     replace (q+S (length gs)) with (S q+length gs) by lia. exact W. }
   destruct fr;cbn [gapsG gapAdjG gapsOKG fst snd fK sH] in *.
   + destruct (Any KE 1 ltac:(discriminate) H) as (e & V & W). exists e. rewrite Nat.sub_0_r. exact (conj V W).
   + destruct (Any K1 0 ltac:(discriminate) H) as (e & V & W). exists e. rewrite Nat.sub_0_r. exact (conj V W).
   + destruct Ok as [->| ->];cbn [Nat.eqb].
     * destruct (rejoin_h mg P 1 q s g R1 L ltac:(lia) H (conj X Gr)) as (v & X0 & V0).
       destruct (tagged_train mg P KE 1 gs R1 L ltac:(discriminate) T1 q v Q ltac:(lia) V0) as (e & V & W).
       exists e. cbn [vtrain]. rewrite X0. split;[exact V|].
       replace (q+S (length gs)-1) with (q+length gs) by lia. exact W.
     * destruct X as [Ga Gb].
       destruct (unwrap_r mg (p4 P) 1 q s g R0 Y Q H ltac:(lia) Gb) as (a & E & M).
       change (flipH 1) with 0 in M. change (if Nat.eqb 1 1 then q else q-1) with q in M. rewrite Gr in M.
       change (4+3 mod 2) with 5 in M.
       destruct gs as [|g2 gs].
       -- exists a. cbn [vtrain length]. rewrite E. split;[reflexivity|].
          replace (q+1-1) with q by lia. exact M.
       -- inversion T1 as [|? ? [X2 Gr2] T2];subst. cbn [length] in *.
          destruct (scale_marker mg P K1 0 q _ a g2 R1 L ltac:(lia) ltac:(discriminate) M X2) as (b2 & E2 & M2).
          rewrite Gr2 in M2.
          destruct (tagged_train mg P K1 0 gs R1 L ltac:(discriminate) T2 (S q) b2 ltac:(lia) ltac:(lia) M2) as (e & V & W).
          exists e. cbn [vtrain]. rewrite E,E2. split;[exact V|].
          replace (q+S (S (length gs))-1) with (S q+length gs) by lia. exact W.
Qed.
Definition feeRange P (y:N) := (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z.
Definition botOKG P (f:gfront) (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,None => taggedGap (Pnx P) G /\ gapsOKG f 1
 | Some y,None => snd f=3 /\ fst f<>FV /\ G=sixGap P /\ feeRange P y
 | None,Some g => f=(FE,3) /\ P mod 4=0 /\ priceA P G /\ priceB P g /\ ChSz P /\ residueB P g=3
 | Some y,Some g => f=(FE,3) /\ G=sixGap P /\ pairOK P y g
 end.
Definition botG (f:gfront) (v:lin3e257_budget.fields) : gfront :=
 let '(_,_,a,b):=v in
 match a,b with
 | None,None => gapsG f 1
 | Some y,None => (match fst f with F1=>FE | _=>FV end,rN y)
 | _,_ => (F1,3)
 end.
Definition midG (f:gfront) c t : gfront := match t with 0=>gapsG f c | S _=>(FE,3) end.
Definition rowGuardG mg d r u m (v:lin3e257_budget.fields) (f:gfront) lo hi :=
 let P:=dP d in let t:=m-u in let h:=u/2 in let c:=savedCount d r u h t in
 rOK mg /\ rOK (mg+1) /\ 128<=P /\ (0<t -> lin3h97_row.rowOK d r u) /\
 guardsW d r u h t /\ pricesFit d r m c /\
 gapsOKG f c /\ (0<t -> snd (gapsG f c)=3 /\ fst (gapsG f c)<>FV) /\
 botOKG P (midG f c t) v /\
 Z.to_nat (mg-536870912)+(Pnx P+39)<=lo /\ hi+rowGrow d r u m+3<=limit P.
Definition rowFrontG d r u m v (f:gfront) := botG (midG f (savedCount d r u (u/2) (m-u)) (m-u)) v.
End lin3i42_link.

Module lin3i44_tape.
Import lin3b2_rle lin3i42_link lin3i03_meter.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper
 lin3e93_sweep.p4 lin3e111_marg.BQ.
Definition atGM (M:Z) n mg P (f:gfront) q (R:list run) (c:Q*tape) : Prop :=
 metAt M n (stateG mg P f q) (den R) c.
End lin3i44_tape.

Module lin3i03_link.
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e714_step lin3e714_train lin3e718_object lin3e727_six lin3f10_guard
 lin3f23_read lin3e723_train lin3e734_frozen lin3e707_cost lin3f27_link lin3e93_sweep lin3h97_link lin3i03_meter.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Lemma bottom_pairS mg P y g q s :
 rOK mg -> 128<=P -> pairOK P y g ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontS mg P FE q s ->
 exists obj len e,StepM s obj len e /\
  frontS (mg+1) (Pnx P) F1 (q+P+4+PEof P) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 L (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=q) by (unfold Pnx in Q;lia).
 destruct (whole_train mg false P q s R1 L Q64 ltac:(lia) H) as (a & Tr & Va).
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as E.
 pose proof (small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Y1.
 destruct (bank_end (mg+1) (p4 (Pnx P)) KE 1 (q+P+1) a y KV 1 (3+(q+P+1))
   ltac:(clear - R1;lia) ltac:(clear - S0 Ya Yb;lia) ltac:(clear - Y1;lia) ltac:(clear - L Q64;lia) ltac:(discriminate) E ltac:(clear - S0 Ya;lia) ltac:(clear - Y1 Yb;lia) eq_refl)
    as (b & O & F).
 rewrite Yr in F. replace (3+(q+P+1)) with (q+P+4) in F by lia.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 assert (WE:wideEnough P (q+P+4)) by (unfold wideEnough;lia).
 destruct (variable_B (mg+1) P (q+P+4) b g ltac:(lia) Ch WE Pb F) as (e & X & K).
 rewrite Rb in K.
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists e.
 split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O') (vobjXM_ok _ _ _ X))|].
 split;[exact K|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(clear - L;lia)),frozen_view. reflexivity.
Qed.
End lin3i03_link.

Module lin3i03_scan.
Import lin3b2_rle lin3e9_unit lin3e17_val lin3e20_zone lin3e41_tow lin3e108_l1 lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order
 lin3e659_bound lin3e675_drop lin3e714_train lin3e715_saved lin3e716_rear lin3e717_paid lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop
 lin3e725_tag lin3e727_six lin3e727_middle lin3e727_object lin3e93_sweep lin3h97_scan lin3i03_meter.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Lemma unit_c mg f P q s gs p g hs y :
 (1<=mg)%Z -> 128<=P -> 1<=p -> 64<=y -> y+3+length hs<=limit P ->
 0<length hs -> Forall (taggedGap P) hs -> endBounds P y g ->
 (exists a,vtrain s (gs++dtsN p)=Some a /\ funding mg f P y 2 a) ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (y+2+length hs) 3 e /\
  forall B,den (trailRuns gs (runsA p (Some g) (trailRuns hs B))) 0inf=obj (den B 0inf).
Proof.
 intros R0 L J Q U H G E (a & T & V) F.
 destruct (close_unit mg f P y a s _ _ hs R0 L Q U H G T V E) as (u & e & O & R & M).
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (trainM_ok _ _ _ R)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split;[exact M|].
 intro B. rewrite (view_unit gs p g (trailRuns hs B) J),trailRuns_den,markers. reflexivity.
Qed.
Section RowC.
Variables (d:ldat) (r:Z) (u0:nat).
Hypothesis Hrow:lin3h97_row.rowOK d r u0.
Lemma paid_c mg f u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h -> h<m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+3+(m-h)) 3 e /\
  forall B,den (paidRear d r u h (remainderAt d r u m h B)) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H J G Q V Pay A.
 destruct Hrow as (L & _ & Hpaid & _ & _). fold P in L.
 set (hs:=skipn h (passGaps d r u m)).
 destruct (lin3f26_generic.row_remaining d r u m h G) as [Len T]. fold hs in Len,T.
 pose proof (Hpaid u (q+P+1) U H ltac:(fold P;lia) Pay) as E.
 destruct (unit_c mg f P q s [sixGap P] P _ hs (q+P+1) R L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) T E
   (whole_train mg f P q s R L Q ltac:(lia) A) A) as (obj & len & e & Run & M & D).
 exists obj,len,e. split;[exact Run|]. split.
 - replace (q+P+3+(m-h)) with (q+P+1+2+length hs) by lia. exact M.
 - intro B. exact (D B).
Qed.
Lemma lean_c mg f u q s p gs :
 let h:=wideMarker d r u in let P:=dP d in
 let x:=valueAt d r u h in
 (1<=mg)%Z -> u0<=u -> 0<length gs -> Forall (taggedGap P) gs ->
 64<=q -> q+P+5+length gs<=limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+4+length gs) 3 e /\
  forall B,den (leanRear d r u h p (trailRuns gs B)) 0inf=obj (den B 0inf).
Proof.
 intros h P x R U J T Q V E D A.
 destruct Hrow as (L & _ & _ & Hmid & Hend). fold P in L.
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (Hmid u (S (S q+j)) p U ltac:(fold P;unfold j;lia) (proj2 E) D) as G.
 destruct (Hend u (q+P+2) U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(4<=Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold h P x in Z0. lia. }
 destruct (unit_c mg f P q s (sixGap P::leanGs p j t) p _ gs (q+P+2) R L ltac:(lia) ltac:(lia) ltac:(lia) J T Out
   (short_train mg f P p q s t R L F Q ltac:(lia) A Z1 G) A) as (obj & len & e & Run & M & I).
 exists obj,len,e. split;[exact Run|]. split.
 - replace (q+P+4+length gs) with (q+P+2+2+length gs) by lia. exact M.
 - intro B. exact (I B).
Qed.
Theorem turn_c mg f u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h ->
 canKeep d r u m -> pricesFit d r u m ->
 (h+2<=m \/ (h<m /\ (tollL P<=valueAt d r u h)%Z)) ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+3+(m-h)) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H (_ & _ & F & X & _) G Alt Q V A.
 destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
 - pose proof Cost as Cost2. apply Z.leb_le in Cost2.
   destruct (paid_c mg f u m q s R U H ltac:(fold h;destruct Alt;lia) G Q V Cost2 A)
     as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split;[exact M|].
   intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
 - pose proof Cost as Cost2. apply Z.leb_gt in Cost2.
   assert (J:h+2<=m) by (destruct Alt as [J|[_ Pay]];[exact J|fold P in Cost2;lia]).
   set (gs:=skipn (S h) (passGaps d r u m)).
   destruct (lin3f26_generic.row_remaining d r u m (S h) G) as [Len T]. fold gs in Len,T.
   pose proof (proj2 (aligned_drop d _ (proj1 (proj2 Hrow)) X (conj F Cost2))) as D.
   destruct (lean_c mg f u q s (fall d (valueAt d r u h)) gs R U ltac:(lia) T Q
     ltac:(fold h P;lia) (conj F Cost2) D A) as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split.
   + replace (q+P+3+(m-h)) with (q+P+4+length gs) by lia. exact M.
   + intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
Qed.
Theorem rewind_c mg u m t :
 let P:=dP d in
 (1<=mg)%Z -> u0<=u -> guardsW d r u m t ->
 forall (f:bool) w s,64<=w -> w+t*(P+3)+m+1<=limit P+savedCount d r u m t ->
 funding mg f P w 3 s ->
 exists obj len e y,StepM s obj len e /\
  funding mg (match t with 0=>f | S _=>false end) P y 3 e /\
  y+savedCount d r u m t=w+t*(P+3)+m /\
  forall B,den (rearAfter d r u m t B) 0inf=obj (den B 0inf).
Proof.
 intros P R U. induction t as [|t IH];intros Can f w s Q L A.
 - pose proof (trainM_ok [] s s eq_refl) as Run0.
   do 2 eexists. exists s,w. split;[exact Run0|]. split;[exact A|].
   split;[cbn [Nat.mul savedCount];lia|]. intro B. reflexivity.
 - destruct (Can t (Nat.lt_succ_diag_r _)) as (H & Step & G & Alt).
   pose proof (savedW_le d r u m t (fun a X=>Can a ltac:(lia))) as Z.
   set (z:=savedCount d r u m t) in *. set (h:=wideMarker d r (u+t)) in *.
   cbn [savedCount] in L. fold h in L.
   rewrite Nat.mul_succ_l in L |- *.
   assert (Hz:h<=z) by (destruct Alt;lia).
   destruct (turn_c mg f (u+t) z w s R ltac:(lia) H Step G Alt Q ltac:(fold h P;lia) A)
     as (o1 & l1 & e1 & Run1 & M1 & D1).
   fold h P in M1.
   destruct (IH (fun a X=>Can a ltac:(lia)) false (w+P+3+(z-h)) e1 ltac:(lia) ltac:(fold z;lia) M1)
     as (o2 & l2 & e2 & y & Run2 & M2 & Y & D2).
   exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,y.
   split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
   split;[destruct t;exact M2|].
   split;[cbn [savedCount];fold h;fold z in Y;lia|].
   intro B. cbn [rearAfter]. rewrite D1,D2. reflexivity.
Qed.
End RowC.
End lin3i03_scan.

Module lin3v23_word.
Import lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e51_sweepv lin3e111_int lin3e111_marg lin3e525_tick lin3e707_train lin3e714_reserve
 lin3f17_item lin3e39_sz lin3f10_guard lin3f23_read lin3e722_place lin3e723_intro lin3e723_word lin3e707_cost lin3f27_link lin3f14_frozen
 lin3f23_bottom lin3e714_step lin3e136_foldv lin3e731_render lin3e51_wakef lin3h97_link lin3e93_sweep lin3e714_train lin3e718_object lin3e735_full
 lin3b1_jump lin3e123_tg lin3e131_tgw lin3e131_foldw lin3e105_skel lin3e735_band.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
Lemma wake_any r X h q p s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z ->
 (BQ q<=Z.of_N (6*LpN p)<=X)%Z ->
 bchk p g=true -> margin r X K1 h q 1 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\
  margin r X K1 (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R A Q C [L U] G F.
 destruct (bounds r _ _ _ _ _ _ R A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 destruct F as (-> & E & -> & H).
 assert (Y:bres I=1) by (unfold bokP in H;lia).
 destruct (frz1F_mg Hd q I p m ltac:(lia) M B L Y) as (a & J & T & V).
 exists a. unfold vfrzW,pW,bnW,isW. rewrite Y,G. cbn [Nat.eqb].
 split;[exact J|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - pose proof (frz1F_sk _ _ _ _ _ J Y) as Fits. rewrite E in Fits. exact Fits.
 - eexists. split;[exact T|]. unfold keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma train_one r P h p q s :
 (1<=r)%Z -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P ->
 margin r (p4 P) K1 h q 0 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) K1 h (q+p) 2 d.
Proof.
 intros R L J Q U F. destruct p as [|p];[lia|].
 destruct (bank_marker r (p4 P) K1 h q 0 s (6*LpF p)%N R
   (small_cost P q L ltac:(unfold limit in U;lia)) (big_price _ L) Q
   ltac:(discriminate) F (N2Z.is_nonneg _) (proj2 (six_bound _ _ ltac:(exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) (proj2 J))))))
   as (u & E & H).
 rewrite six_res in H. replace (q+S p) with (S q+p) by (clear;lia).
 cbn [vtrain dtsN]. rewrite E.
 exact (scale_six r P K1 h p R L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Lemma close_any r X h q s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z ->
 (BQ q<=Z.of_N g<=64*X)%Z -> margin r X K1 h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X KV h (q+3) (rN g) a.
Proof.
 intros R A Q C [L U] F.
 destruct (bounds r _ _ _ _ _ _ R A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & H).
 assert (K:kend (K1,h,q,2) false (rN g)=Some (KV,h,3+q,rN g)) by reflexivity.
 destruct (vend_mg K1 Hd q I false g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ K H)) as (a & E & J & T).
 exists a. split;[exact E|]. split.
 - replace (q+3) with (3+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact J|]. unfold keep,endM,endR in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Theorem lone_head r P q s g :
 let p:=2*P+3 in
 (1<=r)%Z -> 128<=P -> P mod 4=0 -> ChSz P -> 64<=q -> S q<=limit P ->
 priceB P g -> residueB P g=3 -> margin r (p4 (Pnx P)) K1 1 q 1 s ->
 exists a,vitemV s (Bword P g)=Some a /\ margin r (p4 (Pnx P)) KV 0 (q+p+4) 3 a.
Proof.
 intros p R L D Word Q U B T H.
 destruct (long_price _ _ L U) as ([A C] & E).
 destruct (long_price P q L ltac:(lia)) as ([A0 C0] & E0).
 destruct (spare_cost _ L) as [[Y F] G].
 destruct (full_cost _ _ L D B T) as (J & W & Z0). fold p in A,C,E,A0,C0,E0,Y,F,G,J,W,Z0.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X.
 destruct (wake_any r (p4 (Pnx P)) 1 q p s g R X Q ltac:(lia) ltac:(lia)
   (bchk_fz _ _ (child_length _ Word) ltac:(lia) J) H) as (a & Eq & Pw & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 destruct (train_one r _ 0 p (S q) a R I ltac:(unfold Pnx,p;lia) ltac:(lia) E Next) as (d & V & Last).
 destruct (close_any r _ 0 (S q+p) d (g-bneed p)%N R X ltac:(lia) ltac:(lia) ltac:(lia) Last)
    as (y & O & End).
 rewrite Z0 in End. exists y. split.
 - cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw,Bw,V. exact O.
 - replace (q+p+4) with (S q+p+3) by lia. exact End.
Qed.
Theorem word_alone1 mg P (G g:N) q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> priceA P G -> priceB P g -> ChSz P -> residueB P g=3 ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 lin3f27_link.frontAt mg P lin3f27_link.F1 q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  lin3f27_link.frontAt (mg+1) (Pnx P) lin3f27_link.FV (q+2*P+8) e /\
  forall T,den (trailRuns [G] (runsB P (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L D4 ([Ga Gb] & Gr) Pb Ch Rb Q Lim H. unfold lin3f27_link.frontAt in *.
 cbn [lin3f27_link.fK lin3f27_link.fH] in *.
 pose proof (lift_any mg (p4 P) (Pnx P) K1 1 q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X1.
 pose proof (small_cost P q L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 destruct (bank_marker (mg+1) (p4 (Pnx P)) K1 1 q 3 s G ltac:(unfold rOK in R1;(clear - R1;lia)) ltac:(clear - Ga Gb S0;lia) X1 ltac:(unfold Pnx in Q;(clear - L Q;lia))
   ltac:(discriminate) H1 ltac:(cbn [mkGc];(clear - Ga S0;lia)) ltac:(clear - Gb X1;lia)) as (a & Mk & H2).
 rewrite Gr in H2.
 destruct (lone_head (mg+1) P (S q) a g ltac:(unfold rOK in R1;lia) L D4 Ch ltac:(unfold Pnx in Q;lia)
   ltac:(unfold limit in *;rewrite Nat.pow_2_r in *;nia) Pb Rb H2)
   as (y & It & End).
 assert (Mk':vitemV s (VW (WM G))=Some a) by exact Mk.
 do 2 eexists. exists y.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[replace (q+2*P+8) with (S q+(2*P+3)+4) by lia;exact End|].
 intro T. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
Lemma word_from_E0 r P (g:N) q a :
 rOK r -> 128<=P -> P mod 4=0 -> priceB P g -> ChSz P -> residueB P g=3 ->
 Z.to_nat (r-536870912)+(Pnx P+36)<=q -> q+2*P+8<=limit P ->
 margin r (p4 (Pnx P)) KE 0 q 1 a ->
 exists y,vitemV a (Bword P g)=Some y /\ margin r (p4 (Pnx P)) K1 1 (q+2*P+5) 3 y.
Proof.
 intros R1 L D4 Pb Ch Rb Q Lim H2. set (p:=2*P+3).
 destruct (lin3e735_band.full_cost P g L D4 Pb Rb) as (J & W & Z0). fold p in J,W,Z0.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X1.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as L3.
 pose proof (limit_mono P p ltac:(unfold p;lia)) as L4.
 assert (Mono2:(p4 (2*P+4)<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 destruct (upper_room P q L ltac:(lia)) as (Rm & Sc & _). fold p in Rm,Sc.
 destruct (frozen_one r (p4 (Pnx P)) 0 q p a g R1 X1 ltac:(unfold Pnx in Q;lia) Rm ltac:(lia)
   (bchk_fz _ _ (child_length _ Ch) ltac:(unfold p;lia) J) H2) as (c & Eq & Pw' & Bw & Next).
 cbn [Nat.eqb flipH] in Next.
 destruct (units_from r (Pnx P) 1 q 0 c p R1 I ltac:(unfold p,Pnx;lia) ltac:(unfold Pnx in Q;lia)
   ltac:(unfold p;lia) ltac:(left;reflexivity) Next) as (d & V & Last).
 pose proof (small_cost p (q+p) ltac:(unfold p;(clear - L;lia)) ltac:(unfold p,limit in *;rewrite !Nat.pow_2_r in *;(clear - I L L2 L4 Lim Q;nia))) as S1.
 destruct (end_false r (p4 (Pnx P)) 1 (q+p) d (g-lin3e51_wakef.bneed p)%N R1 X1 ltac:(unfold Pnx in Q;lia)
   ltac:(lia) Last) as (y & O & End).
 rewrite Z0 in End.
 exists y. split.
 - cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
 - replace (q+2*P+5) with (q+p+2) by (unfold p;lia). exact End.
Qed.
Theorem pair_one1 mg P y g q s :
 rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> lin3h97_link.pairOK P y g ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 lin3f27_link.frontAt mg P lin3f27_link.F1 q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  lin3f27_link.frontAt (mg+1) (Pnx P) lin3f27_link.F1 (q+3*P+9) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1' L D4 (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=q) by (unfold Pnx in Q;lia).
 unfold lin3f27_link.frontAt in H. cbn [lin3f27_link.fK lin3f27_link.fH] in H.
 destruct (lin3f17_item.paid_train mg K1 1 R1 ltac:(discriminate) P q s L Q64 ltac:(lia) H) as (a & Tr & Va).
 unfold lin3f17_item.creditG in Va.
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+1) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as E.
 pose proof (small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Y1.
 destruct (bank_end (mg+1) (p4 (Pnx P)) K1 1 (q+P+1) a y KE 0 (3+(q+P+1))
   ltac:(clear - R1;lia) ltac:(clear - S0 Ya Yb;lia) ltac:(clear - Y1;lia) ltac:(clear - L Q64;lia) ltac:(discriminate) E ltac:(clear - S0 Ya;lia) ltac:(clear - Y1 Yb;lia) eq_refl)
    as (b & O & F).
 rewrite Yr in F. replace (3+(q+P+1)) with (q+P+4) in F by lia.
 destruct (word_from_E0 (mg+1) P g (q+P+4) b R1' L D4 Pb Ch Rb ltac:(lia) ltac:(lia) F) as (e & X & K).
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O') (lin3f79_base.vitemVC_okL _ _ _ X))|].
 split;[unfold lin3f27_link.frontAt;cbn [lin3f27_link.fK lin3f27_link.fH];replace (q+3*P+9) with (q+P+4+2*P+5) by lia;exact K|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),frozen_rear. reflexivity.
Qed.
End lin3v23_word.

Module lin3i44_pass.
Import List lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e137_cnt lin3e221_blocks lin3e36_res lin3e83_law lin3e35_kap lin3e331_unit
 lin3e707_train lin3f10_guard lin3e216_room lin3e93_sweep lin3f14_child lin3e709_walk lin3e707_token lin3e227_relay lin3e223_place lin3e20_zone
 lin3h05_origin lin3h94_tail lin3h94_fold lin3h96_series lin3i39_walk lin3i39_series lin3f16_price lin3e704_size lin3e703_open lin3e703_balance
 lin3e224_rear lin3e223_cycle lin3i03_meter lin3i03_walk lin3i03_lead.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Definition enteredM (M:Z) m (b:bool) (q c:nat) (Rr:list run) (dst:Q*tape) : Prop :=
 metAt M m (fun e=>entryR 9 (p4 (upperP (S m+2))) b q c e) (den Rr) dst.
Theorem pass_oneS o n Fb Q s0 m0 Rr :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in
 let g:=(bigToken s0 m0-2)%N in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) ->
 carryData ka (indexO o Q+8) (S (S (countO o Q))) s0 m0 ->
 ~enables ka j d -> (4*2^pK ka<=3840*Yq ka i (2+d))%Z ->
 4<=u ->
 forall d0,frontP m Fb d0 ->
 exists obj len e q c,StepM d0 obj len e /\
  q+3=PK ka+7+u*(PK ka+3)+d /\ (c=3 \/ (b=true /\ c=5)) /\
  entryR 9 (p4 (upperP ka)) b q c e /\
  den (rearRunsO o n k a d g Rr) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m k j d a u i g b Ev Lc L Count Gt Cd Bad Full U4 d0 (P & D0).
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K Gt) Cd))). }
 destruct (carried_token ka _ _ s0 m0 K Gt Cd) as ((Tlo & Thi) & Tm).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s0 m0)-2)%Z).
 { unfold g. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in Tlo,Thi,Tm.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact Tm. }
 destruct (series_one o n Q g L Count Gt Bad Full Pay) as (Ser & U1 & Sm & _).
 fold ka m k j d a u i in Ser,Sm.
 pose proof (count_smallO o n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;(clear; lia)).
 assert (R9:rOK (8+1)) by (unfold rOK;(clear; lia)).
 assert (Ub:u<=P0K ka) by lia. assert (Tb:d<=P0K ka) by (clear - Big Cs Sm U4 d ka m u; lia).
 assert (C:PK ka+7+u*(PK ka+3)+d+2<=lin3e707_train.ceiling ka+(2+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). (clear - Big Count Cs H Rg Sm Tm U4 d g ka m u; nia). }
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 destruct (series_walkR 8 ka g d _ u _ R8 K Ser false (PK ka+7) d0
   ltac:(unfold PK;(clear - Big ka; lia)) C D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with b in Lv,I.
 assert (PKb:422<=PK ka) by (unfold PK;(clear - Big ka; lia)).
 assert (Mu:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. (clear - PKb U4 ka u; lia). }
 assert (Fp:(0<p4 (upperP ka))%Z) by (clear - B1 B2 Tlo Up g ka; lia).
 destruct (gap_entryR 8 ka b w1 xs g (p4 (upperP ka)) d1 R8 R9 K ltac:((clear - PKb U4 W0 ka u; lia)) ltac:(destruct b;(clear - B1 B2 C I Tlo Up d g ka u; lia)) Bx Up
   (lift_ok 8 (upperP ka) w1 R8 ltac:(unfold upperP,Pnx;(clear - Mu PKb U4 W0 ka u; lia)))
   ltac:((clear - B1 B2 Thi Tlo Tm Up g ka; lia)) Lv) as (e & V & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ Step (trainM_ok _ _ _ V)) as Run.
 do 2 eexists. exists e,(w1+length xs+(if b then 0 else 1)),(resE b xs g).
 split;[exact Run|]. split;[destruct b;(clear - B1 B2 I Tlo Up d g ka u; lia)|]. split.
 - unfold resE. rewrite Rg. destruct b;[destruct xs;[right;split;reflexivity|left;reflexivity]|left;reflexivity].
 - split;[exact Me|]. symmetry. cbv beta. rewrite <-markers,<-(Eq Rr). reflexivity.
Qed.
Theorem met_pass_one M o n Fb Q s0 m0 Rr src :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in
 let g:=(bigToken s0 m0-2)%N in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) ->
 carryData ka (indexO o Q+8) (S (S (countO o Q))) s0 m0 ->
 ~enables ka j d -> (4*2^pK ka<=3840*Yq ka i (2+d))%Z ->
 4<=u ->
 frontM M m Fb (rearRunsO o n k a d g Rr) src ->
 exists dst q c,src -[tm]->* dst /\
  q+3=PK ka+7+u*(PK ka+3)+d /\ (c=3 \/ (b=true /\ c=5)) /\
  enteredM M m b q c Rr dst.
Proof.
 intros ka m k j d a u i g b Ev Lc L Count Gt Cd Bad Full U4 Fr.
 set (Qe:=fun e:sst=>exists q c,q+3=PK ka+7+u*(PK ka+3)+d /\ (c=3 \/ (b=true /\ c=5)) /\
     entryR 9 (p4 (upperP ka)) b q c e).
 assert (St:forall s,frontP m Fb s -> exists ob len e,StepM s ob len e /\ Qe e /\
   den (rearRunsO o n k a d g Rr) 0inf=ob (den Rr 0inf)).
 { intros s F0.
   destruct (pass_oneS o n Fb Q s0 m0 Rr Ev Lc L Count Gt Cd Bad Full U4 s F0) as (obj & len & e & q & c & St & Eq & Cc & De & Dn).
   exists obj,len,e. split;[exact St|]. split;[exists q,c;exact (conj Eq (conj Cc De))|exact Dn]. }
 destruct (met_step M m (frontP m Fb) Qe _ (den Rr) src St Fr)
   as (dst & Run & (e & W & G & t & (q & c & Eq & Cc & De) & Rp & Ec & Mt)).
 exists dst,q,c. split;[exact Run|]. split;[exact Eq|]. split;[exact Cc|].
 exists e,W,G,t. exact (conj De (conj Rp (conj Ec Mt))).
Qed.
End lin3i44_pass.

Module lin3h99_word.
Import lin3e39_sz lin3e257_budget lin3e722_place lin3e723_intro lin3f27_link lin3h97_link.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper
 lin3e93_sweep.p4 lin3e111_marg.BQ.
Definition botGuardW P fr (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,Some g => fr=FE /\ P mod 4=0 /\ priceA P G /\ priceB P g /\ ChSz P /\ residueB P g=3
 | _,_ => botGuardS P fr v
 end.
End lin3h99_word.

Module lin3w01_ties.
Import List lin3e41_tow lin3e20_zone lin3e584_row lin3f27_link lin3e684_depth lin3e565_tail.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation gapsG := lin3i42_link.gapsG.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e716_iter.rearAfter lin3e93_sweep.p4
 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA
 Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields
 rowGrow midLow rowFront botMg lin3e653_find.limitAt.
Lemma gaps_fv c : 1<=c -> gapsG (FV,3) c=(FE,3).
Proof. destruct c as [|c];[intro H;exfalso;lia|reflexivity]. Qed.
Lemma gaps_f1 c : gapsG (F1,3) c=(F1,3).
Proof. destruct c as [|c];reflexivity. Qed.
Lemma gok_fv c : lin3i42_link.gapsOKG (FV,3) c.
Proof. destruct c;[exact I|left;reflexivity]. Qed.
Lemma gok_f1 c : lin3i42_link.gapsOKG (F1,3) c.
Proof. destruct c;exact I. Qed.
Lemma half_pos u : 2<=u -> 1<=u/2.
Proof. intro H. apply Nat.div_le_lower_bound;lia. Qed.
Lemma len_of x m r : r<4 -> x=9+4*m+r -> thirdLength x=m.
Proof. intros R ->. unfold thirdLength. symmetry. apply (Nat.div_unique _ 4 m r);lia. Qed.
End lin3w01_ties.

Module lin3w01_tiesb.
Import List lin3f27_link.
Local Notation FV := lin3f27_link.FV.
Local Notation gapsG := lin3i42_link.gapsG.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e716_iter.rearAfter lin3e93_sweep.p4
 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA
 Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields
 rowGrow midLow rowFront botMg lin3e653_find.limitAt.
Lemma gaps_other (fr:lin3f27_link.front) c : fr<>FV -> gapsG (fr,3) c=(fr,3).
Proof. intro N. destruct c as [|c];[reflexivity|]. destruct fr;try reflexivity. exfalso. exact (N eq_refl). Qed.
Lemma gok_other (fr:lin3f27_link.front) c : fr<>FV -> lin3i42_link.gapsOKG (fr,3) c.
Proof. intro N. destruct c;[exact I|]. destruct fr;try exact I. exfalso. exact (N eq_refl). Qed.
End lin3w01_tiesb.

Module lin3x03_tape.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e331_unit lin3e714_reserve lin3e594_prefix lin3e725_tag lin3f10_guard
 lin3f27_link lin3h97_link lin3e714_train lin3i42_link lin3i03_meter lin3i44_pass.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper
 lin3e93_sweep.p4 lin3e111_marg.BQ.
Definition settle (fr:front) := match fr with FV=>FE | f=>f end.
Definition slack (fr:front) := match fr with FV=>1 | _=>0 end.
Definition enteredF (M:Z) m (fr:front) (q c:nat) (Rr:list run) (dst:Q*tape) : Prop :=
 metAt M m (stateG 9 (upperP (S m+2)) (fr,c)  q) (den Rr) dst.
Lemma entered_inst M m b q c Rr dst : enteredM M m b q c Rr dst -> enteredF M m (lin3i39_rows.entryFront b) q c Rr dst.
Proof. intro H. destruct b;exact H. Qed.
Theorem met_entered_frontF M m fr q c' d r u sc (B T:list run) (post:list lev) (src:Q*tape) :
 let P:=upperP (S m+2) in
 dP d=P -> 128<=P -> pricesFit d r u sc -> (c'=3 \/ (fr=F1 /\ c'=5)) -> 0<sc -> 64<=q -> q+slack fr+sc<=limit P ->
 runsZ P post T=trailRuns (lin3e594_prefix.passGaps d r u sc) B ->
 enteredF M m fr (q+slack fr) c' (runsZ P post T) src ->
 exists dst,src -[tm]->* dst /\ metAt M m (frontS 9 P (settle fr) (q+sc)) (den B) dst.
Proof.
 intros P Ed P0 [Len Tg] Cc Pos Q Lim W En. rewrite W in En. rewrite Ed in Tg.
 set (gs:=lin3e594_prefix.passGaps d r u sc) in *.
 refine (met_step M m _ _ _ (den B) src _ En).
 intros s H0.
 assert (Ok:gapsOKG (fr,c') (length gs)).
 { rewrite Len. destruct sc;[lia|]. destruct fr;try exact I. cbn. left. destruct Cc as [Cc|[Cc _]];[exact Cc|discriminate]. }
 destruct (gaps_G 9 P (fr,c') gs (q+slack fr) s ltac:(unfold rOK;lia) P0 Tg ltac:(lia) ltac:(rewrite Len;exact Lim) Ok H0)
   as (e & V & Me).
 rewrite Len in Me.
 do 2 eexists. exists e. split;[exact (trainM_ok _ _ _ V)|]. split.
 - unfold frontS. destruct sc as [|a];[lia|]. unfold stateG in Me.
   destruct Cc as [->|(-> & ->)];[destruct fr|];cbn [gapsG gapAdjG slack settle fst snd Nat.eqb] in *;
    match type of Me with lin3e714_reserve.margin _ _ _ _ ?x _ _ => replace x with (q+S a) in Me by lia end;exact Me.
 - rewrite trailRuns_den,markers. reflexivity.
Qed.
End lin3x03_tape.

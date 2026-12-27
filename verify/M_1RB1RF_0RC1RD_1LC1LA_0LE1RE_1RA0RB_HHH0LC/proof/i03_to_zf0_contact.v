(* 8 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e126_to_e402_gate
 e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e232_to_e493_land
 e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e289_to_f80_f31_ten e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack
 e343_to_e695_law e39_to_e365_tight e445_to_i49_final e448_to_f23_slots e491_to_e706_join e51_to_e111_item e51_to_e93_frz e648_to_x93_return
 e674_to_i47_put e678_to_e716_rear e697_to_h22_four e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape
 e736_to_x05_slot e741_to_v11_wordall e84_to_e714_step f14_to_v16_word f17_to_h93_rows i03_to_v13_slot.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v11_loose.
Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train
 lin3e131_foldw lin3e731_render lin3e727_six lin3e525_tick lin3e136_foldv lin3e739_pay lin3e572_start lin3e299_loose lin3e227_upper lin3e93_sweep
 lin3i03_meter.
Local Opaque lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost p4 Aword Bword.
Local Transparent runsZ.
Definition looseRoomG (r:Z) P q :=
 (1<=r<=r)%Z /\ 128<=P /\ P+132+Z.to_nat (r-536870912)<=q /\ q+P+1<=limit P.
Lemma raise_boundG r P q :
 (1<=r<=r)%Z -> 128<=P -> P+132+Z.to_nat (r-536870912)<=q -> lin3xs6_rel.liftR r (p4 (PEof P)) (q+P+1).
Proof. intros (R & _) L Q. apply lin3xs6_rel.liftR_ok;[exact R|unfold PEof;lia]. Qed.
Lemma pay_lastG r P q s g :
 looseRoomG r P q -> looseBand P g -> funding r true P q 3 s ->
 exists d,vobj s (OA (sixGap P::dtsN P) g)=Some d /\
 funding (r+1) false (PEof P) (q+P+3) (rN g) d.
Proof.
 intros ([Pos V] & L & Q & U) [G B] H.
 pose proof (raise_boundG r P q (conj Pos V) L Q) as A.
 destruct (whole_train r true P q s Pos L ltac:(lia) U H) as (a & T & D).
 pose proof (small_cost P _ L U) as S0.
 pose proof (big_price P L) as Y.
 pose proof (lift_reserve r (p4 P) (p4 (PEof P)) K1 0 (q+P+1) 2 a Pos
   ltac:(lia) ltac:(lia) A D) as E.
 destruct (bank_end (r+1) (p4 (PEof P)) K1 0 (q+P+1) a g KE 1 (2+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl)
    as (d & O & F).
 exists d. replace (q+P+3) with (2+(q+P+1)) by lia.
 split;[cbn [vobj];rewrite T;exact O|exact F].
Qed.
Theorem met_read_looseG M n r P q u (R:list run) c :
 let g:=Z.to_N (u-tollL P) in
 looseRoomG r P q -> looseBand P g ->
 metAt M n (fun s=>funding r true P q 3 s) (den (runsZ P (singleton P u) R)) c ->
 exists dst,c -[tm]->* dst /\ metAt M n (fun s=>funding (r+1) false (PEof P) (q+P+3) (rN g) s) (den R) dst.
Proof.
 intros g Room Band At.
 refine (met_step M n _ _ _ (den R) c _ At).
 intros s H.
 destruct (pay_lastG r P q s g Room Band H) as (a & O & F).
 assert (V:vsweepV s [VW (WM (sixGap P));Aword P g]=Some a).
 { destruct P as [|P];[unfold looseRoomG in Room;lia|].
   change (match vmk s (sixGap (S P)) with
   | Some u => match vobj u (OA (dtsN (S P)) g) with
       | Some v => Some v | None => None end
   | None => None end = Some a).
   cbn [vobj vtrain] in O.
   destruct (vmk s (sixGap (S P))) as [z|];[|discriminate].
   change (vobj z (OA (dtsN (S P)) g)=Some a) in O. rewrite O. reflexivity. }
 do 2 eexists. exists a. split;[exact (sweepM_lawCV _ _ _ V)|]. split;[exact F|].
 cbn [singleton loose runsZ trailRuns runsB den]. rewrite Aword_exact. reflexivity.
Qed.
End lin3v11_loose.

Module lin3i03_zone.
Import lin3b2_rle lin3e20_zone lin3e331_unit lin3e525_tick lin3e714_reserve lin3e714_train lin3e718_object lin3e105_skel lin3f10_guard lin3e51_wakef
 lin3f23_bottom lin3e93_sweep lin3h100_zone lin3i03_meter.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Lemma entry_pair r P gs y g q b s :
 let p:=2*P+3 in
 rOK r -> rOK (r+2) -> 128<=P -> Forall (between P P) gs ->
 between P (2*P+6) y -> (rN y=1 \/ rN y=3) -> bchk p g=true -> between P (Pnx P) (g-bneed p) ->
 64<=q -> Z.to_nat (r-536870912)+(P+40)<=q+length gs -> q+length gs+3*P+12<=limit P ->
 margin r (p4 P) K1 0 q b s ->
 exists obj len e,StepM s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 0 (q+length gs+3*P+9) (rN (g-bneed p)) e /\
  forall X,den (trailRuns (gs++[sixGap P]) (runsA P (Some y) (runsB P (Some g) X))) 0inf=obj (den X 0inf).
Proof.
 intros p R0 R2 L Gs Yb Yr Chk Wb Q Q2 U H.
 assert (R1:(1<=r)%Z) by (unfold rOK in R0;lia).
 destruct (wide_train r P P K1 0 gs R1 L (le_n _) ltac:(discriminate) Gs q b s Q ltac:(lia) H) as (d & b' & E & V).
 destruct (staged_pair r P (q+length gs) b' d y g R0 R2 L Q2 U Yb Yr Chk Wb V) as (a & e & O & It & End).
 do 2 eexists. exists e.
 split;[exact (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ E)
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (vitemVM_ok _ _ _ It)))|].
 split;[exact End|].
 intro X. rewrite trailRuns_cat,trailRuns_den,markers,(view_unit [sixGap P] P y _ ltac:(lia)),frozen_rear.
 reflexivity.
Qed.
End lin3i03_zone.

Module lin3v13_scan.
Import lin3b2_rle lin3e9_unit lin3e17_val lin3e20_zone lin3e41_tow lin3e51_sweepv lin3e108_l1 lin3e227_upper lin3e525_tick lin3e573_order
 lin3e659_bound lin3e675_drop lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e716_rear lin3e717_paid lin3e718_object lin3e594_prefix
 lin3e716_iter lin3e695_drop lin3e725_tag lin3e727_six lin3e727_middle lin3e93_sweep lin3h97_scan lin3i03_meter lin3i03_scan.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Definition endF mg P (tight:bool) y e :=
 if tight then margin mg (p4 P) KV 1 (S y) 3 e else funding mg false P y 3 e.
Definition tightAt (d:ldat) (r:Z) u m :=
 let h:=wideMarker d r u in
 if Z.leb (tollL (dP d)) (valueAt d r u h) then Nat.eqb h m else Nat.eqb (S h) m.
Definition guardsV (d:ldat) (r:Z) u m t :=
 forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 0<h /\ canKeep d r v z /\ pricesFit d r v z /\
 ((h+2<=z \/ (h<z /\ (tollL (dP d)<=valueAt d r v h)%Z)) \/
  (a=0 /\ (h<z \/ (h=z /\ (tollL (dP d)<=valueAt d r v h)%Z)))).
Lemma guards_V d r u m t : guardsW d r u m t -> guardsV d r u m t.
Proof. intros G a A. destruct (G a A) as (H & J & K & F). exact (conj H (conj J (conj K (or_introl F)))). Qed.
Lemma savedV_le d r u m t : guardsV d r u m t -> savedCount d r u m t<=m.
Proof.
 intro Can. induction t as [|t IH0];[exact (le_n _)|].
 pose proof (proj2 (proj2 (proj2 (Can t ltac:(lia))))) as V.
 specialize (IH0 (fun a X=>Can a ltac:(lia))). cbn [savedCount]. cbv zeta in V. lia.
Qed.
Lemma unit_last mg f P q s gs p g y :
 (1<=mg)%Z -> 128<=P -> 1<=p -> 64<=y -> y+3<=limit P -> endBounds P y g ->
 (exists a,vtrain s (gs++dtsN p)=Some a /\ funding mg f P y 2 a) ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ endF mg P (negb f) (y+2) e /\
  forall B,den (trailRuns gs (runsA p (Some g) B)) 0inf=obj (den B 0inf).
Proof.
 intros R L J Q U ([A B] & T) (a & E & F) _.
 assert (S0:=small_cost P y L ltac:(unfold limit in U;lia)).
 assert (Fin:exists u,vend a true g=Some u /\ endF mg P (negb f) (y+2) u).
 { destruct f;cbn [negb endF].
   - destruct (bank_end mg (p4 P) K1 0 y a g KE 1 (2+y) R S0 (big_price _ L) Q
       ltac:(discriminate) F A B eq_refl) as (u & V & M).
     rewrite T in M. exists u. split;[exact V|]. replace (y+2) with (2+y) by lia. exact M.
   - destruct (bank_end mg (p4 P) KE 1 y a g KV 1 (3+y) R S0 (big_price _ L) Q
       ltac:(discriminate) F A B eq_refl) as (u & V & M).
     rewrite T in M. exists u. split;[exact V|]. replace (S (y+2)) with (3+y) by lia. exact M. }
 destruct Fin as (u & V & M).
 assert (O:vobj s (OA (gs++dtsN p) g)=Some u) by (cbn [vobj];rewrite E;exact V).
 do 2 eexists. exists u. split;[exact (fullM_motion _ _ _ _ O)|]. split;[exact M|].
 intro B0. rewrite (view_unit gs p g B0 J). reflexivity.
Qed.
Section RowV.
Variables (d:ldat) (r:Z) (u0:nat).
Hypothesis Hrow:lin3h97_row.rowOK d r u0.
Lemma paid_last mg f u q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h -> pricesFit d r u h ->
 64<=q -> q+P+4<=limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ endF mg P (negb f) (q+P+3) e /\
  forall B,den (paidRear d r u h (remainderAt d r u h h B)) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H G Q V Pay A.
 destruct Hrow as (L & _ & Hpaid & _ & _). fold P in L.
 pose proof (Hpaid u (q+P+1) U H ltac:(fold P;lia) Pay) as E.
 destruct (unit_last mg f P q s [sixGap P] P _ (q+P+1) R L ltac:(lia) ltac:(lia) ltac:(lia) E
   (whole_train mg f P q s R L Q ltac:(lia) A) A) as (obj & len & e & Run & M & D).
 exists obj,len,e. split;[exact Run|]. split.
 - replace (q+P+3) with (q+P+1+2) by lia. exact M.
 - intro B. unfold remainderAt. rewrite (skipn_all2 (passGaps d r u h)) by (rewrite (proj1 G);lia).
   exact (D B).
Qed.
Lemma lean_last mg f u q s p :
 let h:=wideMarker d r u in let P:=dP d in
 let x:=valueAt d r u h in
 (1<=mg)%Z -> u0<=u ->
 64<=q -> q+P+5<=limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ endF mg P (negb f) (q+P+4) e /\
  forall B,den (leanRear d r u h p B) 0inf=obj (den B 0inf).
Proof.
 intros h P x R U Q V E D A.
 destruct Hrow as (L & _ & _ & Hmid & Hend). fold P in L.
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (Hmid u (S (S q+j)) p U ltac:(fold P;unfold j;lia) (proj2 E) D) as G.
 destruct (Hend u (q+P+2) U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(4<=Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold h P x in Z0. lia. }
 destruct (unit_last mg f P q s (sixGap P::leanGs p j t) p _ (q+P+2) R L ltac:(lia) ltac:(lia) ltac:(lia) Out
   (short_train mg f P p q s t R L F Q ltac:(lia) A Z1 G) A) as (obj & len & e & Run & M & I).
 exists obj,len,e. split;[exact Run|]. split.
 - replace (q+P+4) with (q+P+2+2) by lia. exact M.
 - intro B. exact (I B).
Qed.
Theorem turn_v mg f u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h ->
 canKeep d r u m -> pricesFit d r u m ->
 (h<m \/ (h=m /\ (tollL P<=valueAt d r u h)%Z)) ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ endF mg P (negb f && tightAt d r u m) (q+P+3+(m-h)) e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H Keep G Alt Q V A.
 destruct (tightAt d r u m) eqn:Tg.
 - rewrite Bool.andb_true_r. unfold tightAt in Tg. fold h in Tg.
   destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
   + pose proof Cost as Cost2. apply Z.leb_le in Cost2. apply Nat.eqb_eq in Tg.
     assert (G':pricesFit d r u h) by (rewrite Tg;exact G).
     destruct (paid_last mg f u q s R U H G' Q ltac:(fold P;lia) Cost2 A) as (obj & len & e & Run & M & I).
     exists obj,len,e. split;[exact Run|]. split.
     * replace (q+P+3+(m-h)) with (q+P+3) by lia. exact M.
     * intro B. unfold putRear. fold h. rewrite Cost. rewrite <-Tg. exact (I B).
   + pose proof Cost as Cost2. apply Z.leb_gt in Cost2. apply Nat.eqb_eq in Tg.
     destruct Keep as (_ & _ & F & X & _).
     pose proof (proj2 (aligned_drop d _ (proj1 (proj2 Hrow)) X (conj F Cost2))) as D.
     destruct (lean_last mg f u q s (fall d (valueAt d r u h)) R U Q ltac:(fold h P;lia) (conj F Cost2) D A)
       as (obj & len & e & Run & M & I).
     exists obj,len,e. split;[exact Run|]. split.
     * replace (q+P+3+(m-h)) with (q+P+4) by lia. exact M.
     * intro B. unfold putRear. fold h. rewrite Cost. unfold remainderAt.
       rewrite (skipn_all2 (passGaps d r u m)) by (rewrite (proj1 G);lia). exact (I B).
 - rewrite Bool.andb_false_r.
   assert (Alt2:h+2<=m \/ (h<m /\ (tollL P<=valueAt d r u h)%Z)).
   { unfold tightAt in Tg. fold h in Tg.
     destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
     - apply Z.leb_le in Cost. apply Nat.eqb_neq in Tg. right. split;[lia|exact Cost].
     - apply Z.leb_gt in Cost. apply Nat.eqb_neq in Tg. left. fold P in Cost. lia. }
   exact (lin3i03_scan.turn_c d r u0 Hrow mg f u m q s R U H Keep G Alt2 Q V A).
Qed.
Theorem rewind_v mg u m t :
 let P:=dP d in
 (1<=mg)%Z -> u0<=u -> guardsV d r u m t ->
 forall (f:bool) w s,64<=w -> w+t*(P+3)+m+1<=limit P+savedCount d r u m t ->
 funding mg f P w 3 s ->
 exists obj len e y,StepM s obj len e /\
  match t with
  | 0=>funding mg f P y 3 e
  | S a=>endF mg P ((match a with 0=>negb f | S _=>true end) && tightAt d r u m) y e
  end /\
  y+savedCount d r u m t=w+t*(P+3)+m /\
  forall B,den (rearAfter d r u m t B) 0inf=obj (den B 0inf).
Proof.
 intros P R U. induction t as [|t IH];intros Can f w s Q L A.
 - pose proof (trainM_ok [] s s eq_refl) as Run0.
   do 2 eexists. exists s,w. split;[exact Run0|]. split;[exact A|].
   split;[cbn [Nat.mul savedCount];lia|]. intro B. reflexivity.
 - destruct t as [|t'].
   + destruct (Can 0 ltac:(lia)) as (H & Step & G & Alt). cbn [savedCount] in H,Step,G,Alt,L|-*.
     rewrite Nat.add_0_r in H,Step,G,Alt,L|-*.
     set (h:=wideMarker d r u) in *.
     assert (Alt2:h<m \/ (h=m /\ (tollL P<=valueAt d r u h)%Z)).
     { destruct Alt as [[J|[J K]]|[_ [J|J]]];[left;lia|left;exact J|left;exact J|right;exact J]. }
     destruct (turn_v mg f u m w s R U H Step G Alt2 Q ltac:(fold h P;lia) A) as (o1 & l1 & e1 & Run1 & M1 & D1).
     fold h P in M1.
     exists o1,l1,e1,(w+P+3+(m-h)). split;[exact Run1|]. split;[exact M1|].
     split;[lia|]. intro B. cbn [rearAfter savedCount]. rewrite Nat.add_0_r. exact (D1 B).
   + destruct (Can (S t') (Nat.lt_succ_diag_r _)) as (H & Step & G & Alt).
     pose proof (savedV_le d r u m (S t') (fun a X=>Can a ltac:(lia))) as Z.
     set (z:=savedCount d r u m (S t')) in *. set (h:=wideMarker d r (u+S t')) in *.
     assert (Alt2:h+2<=z \/ (h<z /\ (tollL (dP d)<=valueAt d r (u+S t') h)%Z)).
     { destruct Alt as [J|[J _]];[exact J|discriminate J]. }
     assert (L2:w+S t'*(P+3)+P+3+m+1<=limit P+h).
     { change (savedCount d r u m (S (S t'))) with h in L. rewrite Nat.mul_succ_l in L. lia. }
     assert (Hz:h<=z) by (destruct Alt2;lia).
     destruct (lin3i03_scan.turn_c d r u0 Hrow mg f (u+S t') z w s R ltac:(lia) H Step G Alt2 Q ltac:(fold h P;lia) A)
       as (o1 & l1 & e1 & Run1 & M1 & D1).
     fold h P in M1.
     destruct (IH (fun a X=>Can a ltac:(lia)) false (w+P+3+(z-h)) e1 ltac:(lia) ltac:(fold z;lia) M1)
       as (o2 & l2 & e2 & y & Run2 & M2 & Y & D2).
     exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,y.
     split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
     split;[destruct t';exact M2|].
     split;[change (savedCount d r u m (S (S t'))) with h;fold z in Y;rewrite Nat.mul_succ_l;lia|].
     intro B. change (rearAfter d r u m (S (S t')) B) with (putRear d r (u+S t') z (rearAfter d r u m (S t') B)).
     rewrite D1,D2. reflexivity.
Qed.
End RowV.
End lin3v13_scan.

Module lin3v13_link.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e729_slots
 lin3f10_guard lin3f27_link lin3f27_fold lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i44_link lin3i44_tape
 lin3v11_tierows lin3v13_slot lin3v13_scan.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition rowGuardV mg d r u h m (v:lin3e257_budget.fields) (f:gfront) lo hi :=
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rOK mg /\ rOK (mg+1) /\ 128<=P /\ (0<t -> lin3h97_row.rowOK d r u) /\
 guardsV d r u h t /\ pricesFit d r m c /\
 gapsOKG f c /\ (0<t -> snd (gapsG f c)=3 /\ fst (gapsG f c)<>FV) /\
 botOKG P (midG f c t) v /\
 Z.to_nat (mg-536870912)+(Pnx P+39)<=lo /\ hi+rowGrow d r u m+3<=limit P.
Lemma row_restV_lo mg d r u h t v f qa s :
 let P:=dP d in
 rOK mg -> rOK (mg+1) -> 128<=P -> (0<t -> lin3h97_row.rowOK d r u) -> guardsV d r u h t ->
 (0<t -> snd f=3 /\ fst f<>FV) ->
 botOKG P (match t with 0=>f | S _=>(FE,3) end) v ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=qa -> qa+t*(P+3)+h+3*P+12<=limit P ->
 stateG mg P f qa s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (match t with 0=>f | S _=>(FE,3) end) v) q' e /\
  qa<=q'+1 /\ q'<=qa+t*(P+3)+h+3*P+9 /\ qa+t*(P+3)<=q'+1+savedCount d r u h t /\
  forall T,den (rearAfter d r u h t (slotRuns P v T)) 0inf=obj (den T 0inf).
Proof.
 intros P R0 R0' L Ok Gd Nv Bg Lo Hi H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 pose proof (savedV_le d r u h t Gd) as Sv.
 destruct t as [|a].
 - cbn [rearAfter].
   destruct (bottom_linkG mg P f v qa s R0 R0' L Bg Lo ltac:(lia) H) as (o & l & e & q' & Run & M & W1 & W2 & D).
   exists o,l,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
 - specialize (Nv ltac:(lia)). specialize (Ok ltac:(lia)). destruct f as [fr b]. cbn [fst snd] in Nv. destruct Nv as [-> Nf].
   set (fb:=match fr with F1=>true | _=>false end).
   assert (M1':funding mg fb P qa 3 s).
   { unfold fb,stateG in *. cbn [fst snd] in H. destruct fr;[exact H|exact H|congruence]. }
   destruct (rewind_v d r u Ok mg u h (S a) R1 (le_n u) Gd fb qa s ltac:(unfold Pnx in Lo;lia)
     ltac:(fold P;lia) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
   fold P in Sz.
   assert (Bot:exists o l e q',StepM e2 o l e /\ stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\
     y<=q'+1 /\ q'<=y+3*P+9 /\ forall T,den (slotRuns P v T) 0inf=o (den T 0inf)).
   { destruct ((match a with 0=>negb fb | S _=>true end) && tightAt d r u h)%bool;cbn [endF] in M2.
     - exact (bottom_linkV mg P v y e2 R0 R0' L Bg ltac:(lia) ltac:(lia) M2).
     - exact (lin3i44_link.bottom_linkG mg P (FE,3) v y e2 R0 R0' L Bg ltac:(lia) ltac:(lia) M2). }
   destruct Bot as (o & l & e & q' & Run & M & W1 & W2 & D).
   do 3 eexists. exists q'.
   split;[exact (StepM_trans _ _ _ _ _ _ _ Run2 Run)|].
   split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
   intro T. rewrite D2,D. reflexivity.
Qed.
Theorem row_afterV_lo mg d r u h m v fr lo hi q s :
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rowGuardV mg d r u h m v (fr,3) lo hi -> u<m -> h<=u/2+1 -> lo<=q<=hi -> fr<>FV ->
 frontS mg P fr (q+c) s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\
  q<=q'+1 /\ q'<=q+rowGrow d r u m /\ q+(m-u)*(P+3)<=q'+1 /\
  forall T,den (rearAfter d r u h t (slotRuns (dP d) v T)) 0inf=obj (den T 0inf).
Proof.
 intros P t0 c0 G Um Hh Q Nf H. unfold rowGuardV,rowGrow,midG in *. cbv zeta in G. fold P in G|-*.
 subst c0. subst t0.
 destruct (m-u) as [|a] eqn:Et;[lia|].
 assert (Es:savedCount d r u (u/2) (S a)=savedCount d r u h (S a)) by reflexivity.
 rewrite Es in G.
 remember (savedCount d r u h (S a)) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & [Len Tg] & Gk & Nv & Bg & Lo & Hi).
 assert (Ag:gapsG (fr,3) c=(fr,3)) by (destruct c;[reflexivity|];destruct fr;[reflexivity|reflexivity|congruence]).
 rewrite Ag in *.
 destruct (row_restV_lo mg d r u h (S a) v (fr,3) (q+c) s R0 R0' L Ok Gd ltac:(intros _;split;[reflexivity|exact Nf]) Bg
   ltac:(fold P;lia) ltac:(fold P;lia) H)
   as (o2 & l2 & e & q' & Run & M & W1 & W2 & W3 & D). fold P in M,W1,W2,W3,D. rewrite <-Ec in W3.
 exists o2,l2,e,q'. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
Qed.
End lin3v13_link.

Module lin3x47_link.
Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e41_tow lin3e51_sweepv lin3e223_place lin3e525_tick lin3e717_paid lin3e716_iter
 lin3e729_slots lin3f10_guard lin3e707_cost lin3f27_link lin3f27_fold lin3e714_step lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low
 lin3i03_meter lin3i44_tape lin3v11_tierows lin3v13_slot lin3v13_scan lin3v13_link lin3e727_six lin3e718_object.
Local Notation endBounds := lin3e717_paid.endBounds.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Lemma bottom_paid mg P v g y s (tight:bool) :
 rOK mg -> rOK (mg+1) -> 128<=P -> botOKG P (FE,3) v -> endBounds P (y+P+1) g ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+15<=limit P ->
 endF mg P tight y s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\ y+P+2<=q' /\ q'<=y+4*P+12 /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some g) (slotRuns P v T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 L Bg ([A B] & Rs) Q Lim H.
 assert (R:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=y) by (unfold Pnx in Q;lia).
 assert (Tr:exists a,vtrain s (sixGap P::dtsN P)=Some a /\ funding mg false P (y+P+1) 2 a).
 { destruct tight;cbn [endF] in H.
   - exact (train_V mg P y s R L Q64 ltac:(lia) H).
   - exact (whole_train mg false P y s R L Q64 ltac:(lia) H). }
 destruct Tr as (a & E & F).
 assert (S0:=small_cost P (y+P+1) L ltac:(unfold limit in Lim;lia)).
 destruct (bank_end mg (p4 P) KE 1 (y+P+1) a g KV 1 (3+(y+P+1)) R S0 (big_price _ L) ltac:(lia)
   ltac:(discriminate) F A B eq_refl) as (u & V & M).
 rewrite Rs in M.
 assert (O:vobj s (OA (sixGap P::dtsN P) g)=Some u) by (cbn [vobj];rewrite E;exact V).
 assert (M':stateG mg P (FV,3) (S (y+P+3)) u).
 { unfold stateG. cbn [fst snd fK sH]. replace (S (y+P+3)) with (3+(y+P+1)) by lia. exact M. }
 destruct (bottom_linkV mg P v (y+P+3) u R0 R1 L Bg ltac:(lia) ltac:(lia) M') as (o2 & l2 & e & q' & Run & M2 & W1 & W2 & D).
 do 3 eexists. exists q'. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) Run)|].
 split;[exact M2|]. split;[lia|]. split;[lia|].
 intro T. rewrite (view_unit [sixGap P] P g _ ltac:(lia)). rewrite D. reflexivity.
Qed.
Definition growP d r u h m := savedCount d r u (u/2) (m-u)+(m-u)*(dP d+3)+h+4*dP d+12.
Theorem row_afterP mg d r u h m v g fr lo hi q s :
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rowGuardV mg d r u h m v (fr,3) lo (hi+P+3) -> (forall y,y<=limit P -> endBounds P y g) ->
 u<m -> h<=u/2+1 -> lo<=q<=hi -> fr<>FV ->
 frontS mg P fr (q+c) s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\
  q<=q'+1 /\ q'<=q+growP d r u h m /\ q+(m-u)*(P+3)<=q'+1 /\
  forall T,den (rearAfter d r u h t (trailRuns [sixGap P] (runsA P (Some g) (slotRuns P v T)))) 0inf=obj (den T 0inf).
Proof.
 intros P t0 c0 G EB Um Hh Q Nf H. unfold rowGuardV,rowGrow,growP,midG in *. cbv zeta in G. fold P in G|-*.
 subst c0. subst t0.
 destruct (m-u) as [|a] eqn:Et;[lia|].
 assert (Es:savedCount d r u (u/2) (S a)=savedCount d r u h (S a)) by reflexivity.
 rewrite Es in G|-*.
 remember (savedCount d r u h (S a)) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & [Len Tg] & Gk & Nv & Bg & Lo & Hi).
 assert (Ag:gapsG (fr,3) c=(fr,3)) by (destruct c;[reflexivity|];destruct fr;[reflexivity|reflexivity|congruence]).
 rewrite Ag in *.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 specialize (Ok ltac:(lia)).
 set (fb:=match fr with F1=>true | _=>false end).
 assert (M1':funding mg fb P (q+c) 3 s).
 { unfold fb,frontS,funding in *. destruct fr;[exact H|exact H|congruence]. }
 destruct (rewind_v d r u Ok mg u h (S a) R1 (le_n u) Gd fb (q+c) s ltac:(unfold Pnx in Lo;lia)
   ltac:(fold P;lia) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P in Sz. rewrite <-Ec in Sz.
 destruct (bottom_paid mg P v g y e2 _ R0 R0' L Bg (EB (y+P+1) ltac:(lia)) ltac:(lia) ltac:(lia) M2)
   as (o & l & e & q' & Run & M & W1 & W2 & D).
 do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run2 Run)|].
 split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D2,D. reflexivity.
Qed.
End lin3x47_link.

Module lin3x92_scan.
Import lin3r_rules lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e38_sz lin3e41_tow lin3e111_int lin3e123_tg lin3e223_place
 lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e659_bound lin3e707_train lin3e716_rear lin3e717_paid lin3e594_prefix lin3e716_iter
 lin3e725_tag lin3e727_six lin3e727_object lin3e105_skel lin3e729_slots lin3f27_link lin3f27_fold lin3h97_link lin3e93_sweep lin3e714_train
 lin3e718_object lin3i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3v11_tierows lin3v13_link.
Local Notation funding := lin3e727_six.funding.
Local Notation endBounds := lin3e717_paid.endBounds.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Lemma start_six_c r f P q b s :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P -> funding r f P q b s ->
 exists a,vmk s (sixGap P)=Some a /\ funding r f P (S q) 2 a.
Proof.
 intros R0 L Q F.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price P L). lia. }
 destruct (scale_marker r P (lin3e727_six.initialK f) (lin3e727_six.initialH f) q b s _ ltac:(lia) L Q (lin3e727_six.activeK f) F G)
   as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. exists a. exact (conj E V).
Qed.
Lemma whole_train_c r f P q b s :
 (1<=r)%Z -> 128<=P -> 64<=q -> q+P+1<=limit P -> funding r f P q b s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ funding r f P (q+P+1) 2 d.
Proof.
 intros R0 L Q U H. destruct (start_six_c r f P q b s R0 L ltac:(lia) H) as (a & E & D).
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 exact (scale_six r P (lin3e727_six.initialK f) (lin3e727_six.initialH f) P ltac:(lia) L (lin3e727_six.activeK f)
    (le_n _) (S q) a ltac:(lia) ltac:(lia) D).
Qed.
Lemma paid_zero d r mg f u m q b s :
 let P:=dP d in let x:=valueAt d r u 0 in
 (1<=mg)%Z -> 128<=P -> wideMarker d r u=0 -> 0<m -> pricesFit d r u m ->
 64<=q -> q+P+4+m<=limit P ->
 (tollL P<=x)%Z -> endBounds P (q+P+1) (Z.to_N (x-tollL P)) ->
 funding mg f P q b s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+3+m) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros P x R L H0 M0 G Q V Cost E A.
 destruct (lin3f26_generic.row_remaining d r u m 0 G) as [Len T].
 set (hs:=skipn 0 (passGaps d r u m)) in *.
 destruct (whole_train_c mg f P q b s R L Q ltac:(lia) A) as (a & Tr & Fa).
 destruct (lin3e727_object.close_unit mg f P (q+P+1) a s ([sixGap P]++dtsN P) _ hs R L ltac:(lia) ltac:(lia) ltac:(lia) T Tr Fa E)
   as (u' & e & O & Rr & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (trainM_ok _ _ _ Rr)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+m) with (q+P+1+2+length hs) by lia. exact Me.
 - intro B. unfold putRear. rewrite H0. fold x. apply Z.leb_le in Cost. fold P. rewrite Cost.
   unfold paidRear,remainderAt. fold hs. fold P. fold x.
   rewrite (view_unit [sixGap P] P _ (trailRuns hs B) ltac:(lia)),trailRuns_den,markers. reflexivity.
Qed.
Lemma zero_fee d r u0 u y :
 let P:=dP d in let x:=valueAt d r u 0 in
 plainRow d r -> lin3f56_lean.clearOK d r u0 -> u0<=u -> 0<u -> y<=limit P ->
 wideMarker d r u=0 -> (tollL P<=x)%Z -> (x-tollL P<=64*p4 P)%Z ->
 endBounds P y (Z.to_N (x-tollL P)).
Proof.
 intros P x A Cl U U0 Y H0 T B.
 pose proof (Cl u y U Y) as D. cbv zeta in D. rewrite H0 in D. fold P x in D. pose proof (lin3e123_tg.BQ_ge y).
 pose proof (proj1 A) as V. pose proof (proj1 (proj2 V)) as L. pose proof (proj1 (proj2 A)) as P4.
 apply lin3e717_paid.end_form.
 - lia.
 - pose proof (plain_digit d r u 0 A U0) as E. fold x in E.
   fold P in P4. change (lin3e38_sz.RegSz P) in L.
   pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
   assert (F:(tollL P mod 4=0)%Z) by (unfold tollL;rewrite (lin3e38_sz.UK_R P L);lia). lia.
Qed.
End lin3x92_scan.

Module lin3xe9_read.
(* A paid visit at marker 0 of a row (paid_zeroL), for the child's register. *)
Import lin3r_rules lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e38_sz lin3e41_tow lin3e111_int lin3e123_tg lin3e223_place
 lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e659_bound lin3e707_train lin3e716_rear lin3e717_paid lin3e594_prefix lin3e716_iter
 lin3e725_tag lin3e727_six lin3e727_object lin3e105_skel lin3e729_slots lin3f27_link lin3f27_fold lin3h97_link lin3e93_sweep lin3e714_train
 lin3e718_object lin3i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3v11_tierows lin3v13_link.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Theorem paid_zeroL d r mg f u m q b s :
 let P:=dP d in let x:=valueAt d r u 0 in
 (1<=mg)%Z -> 128<=P -> wideMarker d r u=0 -> 0<m -> lin3e725_tag.pricesFit d r u m ->
 64<=q -> q+P+4+m<=limit P ->
 (tollL P<=x)%Z -> lin3e717_paid.endBounds P (q+P+1) (Z.to_N (x-tollL P)) ->
 lin3f17_row.rowAt mg P f q b s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ lin3f17_row.rowAt mg P false (q+P+3+m+(if f then 1 else 0)) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros P x R L H0 M0 G Q V Cost E A.
 destruct (lin3f26_generic.row_remaining d r u m 0 G) as [Len T].
 set (hs:=skipn 0 (passGaps d r u m)) in *.
 assert (Rg:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E1. rewrite <-p4_eq,p4S' in E1. pose proof (big_price P L). lia. }
 unfold lin3f17_row.rowAt in A.
 destruct (scale_marker mg P (lin3f17_row.rowK f) (lin3f17_row.rowH f) q b s _ R L ltac:(lia) (lin3f17_row.rowK_ok f) A Rg) as (a & Ea & Va).
 unfold sixGap in Va. rewrite six_res in Va.
 destruct (scale_six mg P (lin3f17_row.rowK f) (lin3f17_row.rowH f) P R L (lin3f17_row.rowK_ok f) (le_n _) (S q) a ltac:(lia) ltac:(lia) Va) as (a2 & Tr & V2).
 replace (S q+P) with (q+P+1) in V2 by lia.
 assert (Tr':vtrain s ([sixGap P]++dtsN P)=Some a2) by (cbn [app vtrain];rewrite Ea;exact Tr).
 destruct (lin3f17_row.row_unit mg P f s a2 _ _ hs (q+P+1) R L ltac:(lia) ltac:(lia) ltac:(lia) T E Tr' V2) as (v & e & O & X & M).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vtrainC_okL _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+m+(if f then 1 else 0)) with (q+P+1+3+length hs-(if f then 0 else 1)) by (destruct f;lia). exact M.
 - intro B. unfold putRear. rewrite H0. fold x. apply Z.leb_le in Cost. fold P. rewrite Cost.
   unfold paidRear,remainderAt. fold hs. fold P. fold x.
   rewrite (lin3e718_object.view_unit [sixGap P] P _ (trailRuns hs B) ltac:(lia)),trailRuns_den,markers. reflexivity.
Qed.
End lin3xe9_read.

Module lin3zf0_contact.
(* the contact row of the frame, met with front FE instead of F1 (levels 7 and 5) *)
Import lin3r_rules lin3e227_upper lin3e525_tick lin3e714_train lin3e727_six lin3e105_skel lin3f10_guard lin3f27_link lin3h97_link lin3h100_zone
 lin3i42_link lin3e739_pay lin3e572_start lin3i03_meter lin3i03_zone lin3i44_tape lin3e331_unit lin3f23_bottom lin3b2_rle lin3e93_sweep lin3e17_val
 lin3e20_zone lin3e136_foldv lin3e731_render lin3e718_object lin3e51_wakef lin3e39_sz lin3e723_intro lin3e737_ramp lin3e723_train lin3e737_frozen
 lin3e734_frozen lin3f14_frozen lin3f23_read lin3e714_step lin3e714_reserve.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper
 lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Lemma entry_pairE r P gs y g q b s :
 (1<=r)%Z -> (r+1<=Z.of_nat P)%Z -> 128<=P -> ChSz P -> Forall (between P P) gs ->
 smallFee P y -> priceB P g -> residueB P g=3 ->
 64<=q -> halfP P<=q+length gs -> q+length gs+P+1<=limit P ->
 margin r (p4 P) KE 1 q b s ->
 exists obj len e,StepM s obj len e /\ funding (r+1+1) true (Pnx P) (q+length gs+3*P+8) 3 e /\
  forall X,den (trailRuns (gs++[sixGap P]) (runsA P (Some y) (runsB P (Some g) X))) 0inf=obj (den X 0inf).
Proof.
 intros R1 Rp L Ch Gs (Y1 & Y2) Pb Rb Q Q2 U H.
 destruct (wide_train r P P KE 1 gs R1 L (le_n _) ltac:(discriminate) Gs q b s Q ltac:(lia) H) as (d & b' & E & V).
 destruct (wide_six r P P KE 1 (q+length gs) b' d R1 L (le_n _) ltac:(discriminate) ltac:(lia) U V) as (a & Tr & Va).
 set (q1:=q+length gs) in *.
 pose proof (big_price (halfP P) ltac:(unfold halfP;lia)) as B0.
 pose proof (lin3f31_pair.p4_le P (halfP P) ltac:(unfold halfP;lia)) as M0.
 pose proof (lin3e707_cost.small_cost P (q1+P+1) L ltac:(unfold limit in U;lia)) as S0.
 pose proof (lin3e714_reserve.lift_reserve r (p4 P) (p4 (halfP P)) KE 1 (q1+P+1) 2 a R1 ltac:(pose proof (big_price P L);lia) ltac:(lia)
   (raise_bound r P (halfP P) (q1+P+1) ltac:(lia) L ltac:(unfold halfP;lia) ltac:(lia)) Va) as Va1.
 destruct (bank_end (r+1) (p4 (halfP P)) KE 1 (q1+P+1) a y KV 1 (3+(q1+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) Va1 ltac:(lia) ltac:(lia) ltac:(rewrite Y2;reflexivity)) as (c & O & F).
 rewrite Y2 in F.
 assert (W:wideEnough P (3+(q1+P+1))) by (apply wider;lia).
 destruct (staged_B (r+1) P (3+(q1+P+1)) c g ltac:(lia) ltac:(lia) Ch W Pb F) as (e & Ob & I).
 rewrite Rb in I.
 pose proof (lin3e131_foldw.vobjZ_W _ _ _ (lin3e126_foldz.vobjX_Z _ _ _ Ob)) as J.
 assert (V2:vitemV c (Bword P g)=Some e) by exact J.
 do 2 eexists. exists e.
 split;[exact (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ E)
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ ltac:(cbn [vobj];rewrite Tr;exact O)) (vitemVM_ok _ _ _ V2)))|].
 split;[replace (q1+3*P+8) with (3+(q1+P+1)+PEof P) by (unfold PEof;lia);exact I|].
 intro X. rewrite trailRuns_cat,trailRuns_den,markers,(view_unit [sixGap P] P y _ ltac:(lia)),frozen_rear.
 reflexivity.
Qed.
Theorem met_top_rearE M n r T gs y g u (R:list run) c q b :
 let C:=Pnx T in let qe:=q+length gs+3*T+8 in let gl:=Z.to_N (u-tollL C) in
 (1<=r)%Z -> (r+1<=Z.of_nat T)%Z -> 128<=T -> ChSz T -> Forall (between T T) gs ->
 smallFee T y -> priceB T g -> residueB T g=3 ->
 64<=q -> halfP T<=q+length gs -> q+length gs+T+1<=limit T ->
 lin3v11_loose.looseRoomG (r+2) C qe -> looseBand C gl ->
 atGM M n r T (FE,b) q (runsZ T ((gs++[sixGap T],Some y,Some g)::singleton C u) R) c ->
 exists dst,c -[tm]->* dst /\ metAt M n (fun s=>funding (r+2+1) false (PEof C) (qe+C+3) (rN gl) s) (den R) dst.
Proof.
 intros C qe gl R0 R2 L Ch Gs Yb Pb Rb Q Q2 U Room Band At.
 assert (St:forall s,stateG r T (FE,b) q s -> exists ob len e,StepM s ob len e /\ funding (r+2) true C qe 3 e /\
   den (runsZ T ((gs++[sixGap T],Some y,Some g)::singleton C u) R) 0inf=ob (den (runsZ C (singleton C u) R) 0inf)).
 { intros s F. unfold stateG in F. cbn [fst snd fK sH] in F.
   destruct (entry_pairE r T gs y g q b s R0 R2 L Ch Gs Yb Pb Rb Q Q2 U F) as (o & l & e & Run & V & D).
   replace (r+1+1)%Z with (r+2)%Z in V by lia.
   exists o,l,e. split;[exact Run|]. split;[exact V|]. rewrite <-D. reflexivity. }
 destruct (met_step M n _ _ _ _ c St At) as (mid & Run1 & Sc).
 destruct (lin3v11_loose.met_read_looseG M n (r+2) C qe u R mid Room Band Sc) as (dst & Run2 & Rear).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|exact Rear].
Qed.
End lin3zf0_contact.

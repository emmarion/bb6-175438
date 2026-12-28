(* 38 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e107_to_e472_return e110_to_e766_turn
 e111_conv_to_int e112_to_e216_room e115_to_e211_gate e121_to_e202_path e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e137_to_e293_walk
 e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e206_to_e618_low e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit
 e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows
 e326_to_e326_convert e331_to_e709_stage e33_to_e108_tow e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin
 e39_to_w48_pow e407_to_e490_ten e445_to_i49_final e448_to_e450_trail e478_to_e478_gen e478_to_f03_fits e488_to_e607_rise e494_to_h10_route e495_to_e498_short
 e516_to_e581_gate e51_to_e107_sweep e54_to_e90_res e556_to_i44_tape e708_to_v21_tight e741_to_v07_marg e74_to_e96_ind e77_to_e98_inst e83_to_e105_model
 e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi f01_to_f03_head f10_to_f10_stage r_to_t_count v07_to_xw2_touch.
From L3 Require lin3f14_gap lin3xs8_ladcell.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e771_walk.
Import lin3e41_tow lin3e318_three lin3e570_row lin3e664_solid lin3e766_roll lin3e716_turn lin3e103_asc lin3e20_zone lin3e672_lean lin3e716_rear
 lin3e716_iter lin3e664_prefix lin3e695_drop lin3e594_prefix lin3e544_head lin3e530_ledger lin3e573_order lin3e316_wide.
Local Open Scope nat_scope.
Local Opaque valueAt rowIn rowPrice.
Lemma walk_flat P x pre R post T A B :
 A=runsZ P pre R -> runsZ P post T=B ->
 walks P x pre R post T -> walks P x [] A [] B.
Proof.
 intros -> <- H. unfold walks,AscW,AscWR,denZ. cbn [runsZ]. exact H.
Qed.
Local Transparent valueAt.
Lemma saved_start d r u :
 viable d r -> rapid d -> (forall i,i<u -> (rowPrice d r i<=dM d)%Z) ->
 intact d r u (u/2).
Proof.
 intros (D & A & C & _) (_ & _ & _ & Cap & _) Old.
 unfold intact,solid,saved,ledger,tagged.
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (Nat.div_mod u 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 assert (J:i<=(u-1)/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (Nat.Div0.mul_div_le (u-1) 2).
 pose proof (mark_order d r (u-1) i (u-1) ((u-1)/2) D C ltac:(lia) ltac:(lia) (le_n _) J) as M.
 change (valueAt d r (u-1) i<=rowPrice d r (u-1))%Z in M.
 pose proof (Old (u-1) ltac:(lia)). pose proof (proj2 (proj2 (wide_bounds _ A))).
 unfold valueAt in M. lia.
Qed.
Lemma next_pass_at d r u m b B :
 viable d r -> rapid d -> linedUp d -> u<=b -> (u=b -> intact d r u m) ->
 (forall t,canKeep d r (u+t) (savedCount d r u m t)) ->
 walks (dP d) (rowIn d r b) [] (afterPasses d r u m b B) [] (afterPasses d r u m (S b) B).
Proof.
 intros V Rap Line J Initial Keep.
 assert (E:u+(b-u)=b) by lia.
 specialize (Keep (b-u)). rewrite E in Keep. destruct Keep as (M & Fit & F & Dig & Permit).
 assert (I:intact d r b (savedCount d r u m (b-u))).
 { destruct (b-u) as [|t] eqn:U.
   - replace b with u by lia. apply Initial. lia.
   - cbn [savedCount]. replace b with (S (u+t)) by lia. exact (proj1 (proj2 (usable _ _ (u+t) V))). }
 assert (Old:kept d r b (savedCount d r u m (b-u)) (afterPasses d r u m b B) [] (rearAfter d r u m (b-u) B))
   by exact (conj I eq_refl).
 destruct (turn_kept _ _ _ _ _ _ _ V Rap Line Permit Old M Fit F Dig)
   as (Y & pre & T & post & Eq & Act & End).
 refine (walk_flat _ _ _ _ _ _ _ _ Eq _ Act).
 unfold afterPasses. replace (S b-u) with (S (b-u)) by lia.
 cbn [savedCount rearAfter]. rewrite E. exact (proj2 End).
Qed.
Lemma next_pass d r u m b B :
 viable d r -> rapid d -> linedUp d -> u<=b -> intact d r u m ->
 (forall t,canKeep d r (u+t) (savedCount d r u m t)) ->
 walks (dP d) (rowIn d r b) [] (afterPasses d r u m b B) [] (afterPasses d r u m (S b) B).
Proof. intros V Ra Li J I. exact (next_pass_at _ _ _ _ _ _ V Ra Li J (fun _=>I)). Qed.
End lin3e771_walk.

Module lin3e771_retry.
(* A paid row can always advance one more turn once its starting date
   is ready for the new deadline. The first turn is included. *)
Import lin3e41_tow lin3e227_upper lin3e570_row lin3e672_lean lin3e695_edge lin3e716_iter lin3e729_caller lin3e729_row lin3e729_slots lin3e766_roll
 lin3e771_walk.
Local Open Scope nat_scope.
Local Opaque rowPrice tollL returnFields.
Lemma paid_keep d r i u m : readyRow d r i u (S m) -> u<=m ->
 (tollL (dP d)<=rowPrice d r u)%Z ->
 forall t,canKeep d r (u+t) (savedCount d r u (u/2) t).
Proof.
 intros Ready Um Tl.
 destruct (Ready ltac:(lia)) as (V & L & Rap & Long & Line & Dig).
 pose proof (proj2 (first_iff d r u V Rap) Tl) as Fit.
 exact (keep_later d r u (u/2) i V L Rap Long ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)
   Fit (forced_fit _ _ _ Rap Fit) Dig).
Qed.
Theorem paid_pass d r i u m T :
 readyRow d r i u (S m) -> (forall a,a<u -> (rowPrice d r a<=dM d)%Z) -> u<=m ->
 (tollL (dP d)<=rowPrice d r u)%Z ->
 let B:=slotRuns (dP d) (returnFields d r u) T in
 walks (dP d) (rowIn d r m) [] (afterPasses d r u (u/2) m B) [] (afterPasses d r u (u/2) (S m) B).
Proof.
 intros Ready Old Um Tl B.
 destruct (Ready ltac:(lia)) as (V & _ & Rap & _ & Line & _).
 apply (next_pass d r u (u/2) m B V Rap Line Um (saved_start d r u V Rap Old)).
 exact (paid_keep d r i u m Ready Um Tl).
Qed.
End lin3e771_retry.

Module lin3e670_initial.
Import lin3e223_place lin3e504_hist lin3e257_measured lin3e259_index lin3e9_unit lin3e573_order lin3e505_clock lin3e257_forget.
Local Open Scope nat_scope.
Local Opaque lin3h15_e504_hist.due lowD.
Definition rootEmpty k C :=
 C mod 2=0 /\ (valueAt (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C)<=AP (upperP k))%Z.
Lemma phase_blank C m G a b :
 ordinary C (m,G,a,b) -> C mod 2=0 -> a=None.
Proof.
 intros [H _] E. destruct a;[|reflexivity]. unfold lin3e259_index.clockAt in H.
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)).
 destruct b;cbn [phaseR] in H;lia.
Qed.
Local Transparent lowD.
End lin3e670_initial.

Module lin3e695_law.
Import Individual62 lin3e41_tow lin3e257_measured lin3e504_hist lin3e570_row lin3e227_upper lin3e9_unit.
Local Open Scope nat_scope.
Definition rootFirst k C :=
 let d:=lowD k 3 in let x:=rowPrice d (lin3e504_hist.due k 0) C in
 (tollL (dP d)<=x)%Z \/ (C mod 2=1 /\ (AP (dP d)<x)%Z).
End lin3e695_law.

Module lin3e669_first.
Import lin3e221_loop lin3e223_place lin3e41_tow lin3e666_tail lin3e504_hist lin3e257_measured lin3e227_upper lin3e573_order lin3e669_align
 lin3e556_run lin3e669_entry.
Local Open Scope nat_scope.
Local Opaque lin3h15_e504_hist.due rootLen.
Lemma root_split n :
 flexible (upperP (level n)) (onRoot n).
Proof.
 intros R j z c T w H E. exact (change_tail _ _ _ _ _ _ _ _ E H).
Qed.
Definition rootPays k C :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 (tollL (dP d)<=valueAt d r C (rootLen k C))%Z.
End lin3e669_first.

Module lin3e696_last.
Import Individual62 lin3e41_tow lin3e573_order lin3e653_find lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e227_upper lin3e9_unit
 lin3e695_law lin3e669_align lin3e669_first.
Local Open Scope nat_scope.
Local Opaque valueAt.
Definition rootFull k C :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 (tollL (dP d)<=valueAt d r C (markerAt 2 C))%Z.
Lemma full_last k C :
 4<=k -> rootFull k C -> rootFirst k C \/
 (rootPays k C /\ rootLen k C=markerAt 2 C).
Proof.
 intros K X.
 set (d:=lowD k 3). set (r:=lin3e504_hist.due k 0).
 set (m:=markerAt 2 C). set (h:=rootLen k C).
 change (tollL (dP d)<=valueAt d r C m)%Z in X.
 destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) m)
   as [J [E _]].
 change (h<=m) in J.
 change (h=m \/ (valueAt d r C h<=?AP (dP d))%Z=false) in E.
 destruct E as [E|E].
 - right. split;[unfold rootPays;fold d r h;rewrite E;exact X|exact E].
 - apply Z.leb_gt in E. destruct (Nat.eq_dec h m) as [A|A].
   + right. split;[unfold rootPays;fold d r h;rewrite A;exact X|exact A].
   + left. destruct (Nat.eq_dec (C mod 2) 0) as [Y|Y].
     * left. assert (B:m=C/2).
       { unfold m,markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)).
         pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
       rewrite B in X. exact X.
     * right. split;[pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia|].
       pose proof (proj1 (bottom_ready k K)) as V.
       pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.Div0.mul_div_le (C+1) 2).
       pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
       pose proof (Nat.Div0.mul_div_le C 2). unfold m,markerAt in J,A.
       exact (Z.lt_le_trans _ _ _ E (mark_order d r C h C (C/2) (proj1 V)
          (proj1 (proj2 (proj2 V))) ltac:(lia) ltac:(lia) (le_n _) ltac:(lia))).
Qed.
End lin3e696_last.

Module lin3e696_law.
Import Individual62 lin3e695_law lin3e670_initial lin3e696_last.
Local Open Scope nat_scope.
Definition rootCase k C := rootFirst k C \/ rootFull k C \/ rootEmpty k C.
End lin3e696_law.

Module lin3e729_inner.
Import lin3e221_loop lin3e437_six lin3e554_source lin3e650_root lin3e653_start lin3e729_caller.
Definition beforeTwo n T c :=
 let k:=level n in let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 exists z,callerState n [] d r T x z c /\ returnedRow d r x z [].
End lin3e729_inner.

Module lin3e786_fields.
(* Read the row without any assumption on the remaining tape B. *)
Import List Arith Lia ZArith NArith Individual62 ES_v3 lin3r_rules lin3e20_zone lin3e34_tr lin3e41_tow lin3e530_ledger lin3e594_prefix lin3e664_solid
 lin3e221_loop lin3e257_measured lin3e259_index lin3e504_hist lin3e514_deficit lin3e548_cut lin3e558_quiet lin3e558_idle lin3e669_origin lin3e669_entry
 lin3e669_first lin3e551_read lin3e720_land lin3e786_clock ListNotations.
Local Open Scope nat_scope.
Local Opaque slots.
Theorem landed_fields n C c B :
 let k:=level n in let d:=lowD k 3 in let r:=due k 0 in let m:=markerAt 2 C in
 let rs:=saved d r C m in
 4<=k -> lin3e548_cut.firstOver k C -> arrived n C B c ->
 exists G a b,slots k C=(m,G,a,b) /\ lin3h15_e505_clock.ordinary C (length rs,G,a,b) /\
 stocked (dP d) (dM d) [lvOf (dP d) (rs,G,a,b)] /\ intact d r C m /\
 onRoot n B C [lvOf (dP d) (rs,G,a,b)] c.
Proof.
 intros k d r m. cbv zeta.
 intros K F (R & w & (z & (rs & G & a & b & t & Eq & I & E & O) & Stock & Vis & H & Y) & Rear).
 subst z. cbn [tl] in Y. subst w. rewrite visible_row in Vis.
 assert (W:saved d r C m=rs).
 { unfold d,r,m. rewrite bottom_writes by (lia || (pose proof (bottom_age k C K F);lia)). exact (eq_sym E). }
 clear E. subst rs. change (runsZ (upstairs k) t R=B) in Rear.
 exists G,a,b. split.
 - symmetry. unfold saved,ledger in Vis. rewrite length_map,length_seq in Vis. exact Vis.
 - split;[exact O|]. split.
   + unfold rootStock in Stock. apply lin3e558_quiet.read_stock.
     apply lin3e558_quiet.read_stock in Stock. exact Stock.
   + split;[exact I|]. apply (root_split n R C _ c _ _ H). rewrite <-Rear. reflexivity.
Qed.
End lin3e786_fields.

Module lin3e696_return.
Import Individual62 lin3e548_cut lin3e257_measured lin3e504_hist lin3e669_origin lin3e695_turn lin3e504_class.
Local Open Scope nat_scope.
Lemma root_later k C :
 4<=k -> lin3e548_cut.firstOver k C ->
 markedFrom (lowD k 3) (lin3e504_hist.due k 0) (S C).
Proof.
 intros K F Q j L J.
 pose proof (bottom_age k C K F). pose proof (Nat.Div0.mul_div_le (S C) 2).
 rewrite bottom_price by lia.
 exact (proj2 (lin3e504_class.marker_class k (S Q) j ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
End lin3e696_return.

Module lin3e696_rise.
Import Individual62 lin3e41_tow lin3e548_cut lin3e573_order lin3e664_prefix lin3e663_drift lin3e257_measured lin3e259_index lin3e504_hist
 lin3e669_origin lin3e675_zero lin3e695_edge lin3e570_row lin3e227_upper lin3e318_three lin3e665_align lin3e669_align lin3e546_gate lin3e504_update
 lin3e38_fin.
Local Open Scope nat_scope.
Local Opaque rowPrice valueAt.
Lemma large_next d r u j :
 viable d r -> rapid d -> (50<=dlam d)%Z -> j<=u ->
 (dM d<valueAt d r u j)%Z ->
 (tollL (dP d)<=valueAt d r (S u) j)%Z.
Proof.
 intros [D _] (_ & G & B & _ & _ & T) L J U.
 rewrite aged_mark by assumption. nia.
Qed.
Lemma root_spent k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 4<=k -> lin3e548_cut.firstOver k C ->
 (dM d<valueAt d r C (markerAt 2 C))%Z.
Proof.
 intros d r K H.
 pose proof (proj1 (proj2 (first_prefix k C K H))) as M.
 unfold d,r. rewrite bottom_price by lia. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
 change (lin3e38_fin.M2K k<old k (S C) (markerAt 2 C))%Z.
 apply Z.nle_gt. intro N. apply (proj2 H).
 exact (proj2 (limit_iff k C ltac:(lia)) N).
Qed.
Lemma root_next k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 4<=k -> lin3e548_cut.firstOver k C ->
 fitsRow d r (S C) (markerAt 2 C) /\ forced d r (S C).
Proof.
 intros d r K F. destruct (bottom_ready k K) as [V A].
 assert (H:(tollL (dP d)<=rowPrice d r (S C))%Z).
 { change (tollL (dP d)<=valueAt d r (S C) (S C/2))%Z.
   replace (S C/2) with (markerAt 2 C) by (unfold markerAt;rewrite Nat.add_1_r;reflexivity).
   exact (large_next d r C _ V A ltac:(change (50<=68317413376)%Z;lia)
      (proj1 (proj2 (first_prefix k C K F))) (root_spent _ _ K F)). }
 pose proof (proj2 (first_iff d r (S C) V A) H) as T.
 split;[unfold markerAt;rewrite Nat.add_1_r;exact T|exact (forced_fit d r _ A T)].
Qed.
End lin3e696_rise.

Module lin3e716_seed.
Import Individual62 lin3e663_drift lin3e675_zero lin3e716_rear lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e548_cut
 lin3e669_origin lin3e669_first lin3e669_align lin3e716_fields lin3e716_empty lin3e670_initial lin3e695_edge lin3e695_law lin3e695_low lin3e696_rise
 lin3e696_return.
Local Open Scope nat_scope.
Local Opaque rootLen.
Definition rootSeed k C u m B :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let j:=markerAt 2 C in
 exists G a b T,rootFields k C G a b T /\
 let orig:=originalRear k G a b T in
 ((rootFirst k C /\ u=C /\ m=j /\ B=orig) \/
 (rootPays k C /\ rootLen k C=j /\ u=S C /\ m=j /\ B=paidRear d r C j orig) \/
 (rootEmpty k C /\ a=None /\ u=S C /\ m=S j /\ B=extraRear d r C j G b T)).
Lemma first_initial k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 4<=k -> rootFirst k C -> fitsRow d r C (markerAt 2 C) /\ forced d r C.
Proof.
 intros d r K T. destruct (bottom_ready k K) as [V A].
 assert (B:fitsRow d r C (markerAt 2 C) /\ forced d r C).
 { pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
   pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)).
   destruct T as [T|[E T]].
   - pose proof (proj2 (first_iff d r C V A) T) as X. split;[|exact (forced_fit d r C A X)].
     unfold markerAt,fitsRow in *. destruct X as [X|[X P]];[left;lia|right;split;[lia|exact P]].
   - destruct (reached_bar d r C (C/2) (le_n _) T) as [P U].
     split;[left;unfold markerAt;lia|exact P]. }
 exact B.
Qed.
Lemma seed_ready k C u m B :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 4<=k -> lin3e548_cut.firstOver k C -> rootSeed k C u m B ->
 C<=u<=S C /\ forall t,canKeep d r (u+t) (savedCount d r u m t).
Proof.
 intros d r K F (G & a & b & T & Fields & Case).
 destruct (bottom_ready k K) as [V A].
 pose proof (proj1 (proj2 (first_prefix k C K F))) as M.
 assert (Next:forall j,markerAt 2 C<=j<=S C ->
  forall t,canKeep d r (S C+t) (savedCount d r (S C) j t)).
 { intros j [P U]. destruct (root_next k C K F) as [W H].
   refine (keep_later d r (S C) j 0 V eq_refl A (bottom_long k C (S C) K F ltac:(lia))
    U _ H (root_later k C K F)).
   unfold fitsRow in *. fold d r in W. destruct W as [X|[X Y]];[left;lia|right;split;[lia|exact Y]]. }
 destruct Case as [(X & -> & -> & _)|[(_ & _ & -> & -> & _)|(_ & _ & -> & -> & _)]].
 - destruct (first_initial k C K X) as [J H]. split;[lia|].
   exact (keep_later d r C _ 0 V eq_refl A (bottom_long k C C K F (le_n _))
     M J H (root_marks k C K F)).
 - split;[lia|apply Next;lia].
 - split;[lia|apply Next;lia].
Qed.
End lin3e716_seed.

Module lin3e716_rise.
Import Individual62 lin3e716_iter lin3e257_measured lin3e504_hist lin3e671_law lin3e716_seed.
Local Open Scope nat_scope.
Local Opaque rootDate rearAfter rootSeed.
Definition rootRear k q T :=
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 exists u m B,rootSeed k C u m B /\ u<q /\
 T=rearAfter d r u m (S (q-u)) B.
End lin3e716_rise.

Module lin3e700_cross.
Import Individual62 lin3r_rules lin3e115_entry lin3e137_cnt lin3e213_pair lin3e221_full lin3e221_loop lin3e223_cycle lin3e368_origin lin3e369_cycle
 lin3e36_res lin3e36_resK lin3e221_place lin3e222_child lin3e222_five lin3e222_pair lin3e448_cross lin3e699_pin lin3e93_sweep.
Local Open Scope nat_scope.
Definition fourthArrival n irr k i t l r g :=
 let ka:=level n in
 before_merge ka (i+6) (S (S t)) (produced ka i t)
    (restAt ka irr (cntA (S n) irr) (fourMore k) l) (olderGap ka g r).
Theorem finish_partial n irr k nn t W l r c z :
 let ka:=level n in let N:=cntA (S n) irr in let b:=pairBase ka irr k in
 let i:=firstIndex irr k in
 i0K ka+2<=i -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 fourthFailure ka i t -> S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 slot n irr (S k) (S t) (Placed W) l r c ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 (p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 arrival_data ka (i+6) (S (S t)) /\
 c -[tm]->+ fourthArrival n irr k i t l r g.
Proof.
 intros ka N b i I J F Y (A & B & C & D & _) U R H g w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (ample_guard ka _ _ _ z K B ltac:(lia) R) as (O & V).
 destruct (pay_bound ka z g K U V) as (Pay & Bound).
 unfold fourMore in J.
 assert (L:forall h, k<=h -> i6K ka (pairBase ka irr h)=i+2*(h-k) /\
    pairBase ka irr h=b+2*(h-k) /\ i0K ka+2<=firstIndex irr h).
 { unfold b,pairBase,i6K,i,firstIndex in *;(clear - I b ka;lia). }
 destruct (L (S k) ltac:(lia)) as (L1 & Y1 & I1).
 destruct (L (S (S k)) ltac:(clear;lia)) as (L2 & Y2 & I2).
 destruct (L (S (S (S k))) ltac:(lia)) as (L3 & Y3 & I3).
 replace (2*(S k-k)) with 2 in L1 by lia.
 replace (2*(S (S k)-k)) with 4 in L2 by (clear;lia).
 replace (2*(S (S (S k))-k)) with 6 in L3 by lia.
 pose proof (unpack n irr (S k) _ _ _ _ _ ltac:(fold N;lia) H) as H0.
 rewrite <-L1 in B,O.
 destruct (complete_merge ka nn (pairBase ka irr (S k)) (S t) _ _ _ _ K F ltac:(clear - Y Y1 b ka;lia) B O H0) as (_ & _ & x & P & State1).
 rewrite L1 in State1.
 pose proof (pack n irr (S k) _ _ l _ _ I1 ltac:(fold N;lia) State1) as S1.
 pose proof (unpack n irr (S (S k)) _ _ _ _ _ ltac:(fold N;lia) S1) as H1.
 rewrite <-L2 in C.
 destruct (placement ka nn (pairBase ka irr (S (S k))) (S t) _ _ _ _ K F ltac:(lia) C H1) as (_ & y & Q & State2).
 rewrite L2 in State2. fold w in State2.
 pose proof (pack n irr (S (S k)) _ _ l _ _ I2 ltac:(fold N;lia) State2) as S2.
 assert (E:firstIndex irr (S (S (S k)))=i+6) by (unfold i,firstIndex;lia).
 rewrite <-E in D.
 destruct (cross_placed n irr (S (S (S k))) _ _ _ _ _ nn J F ltac:(fold ka;lia) D S2) as (Z & Run).
 rewrite E in Z,Run.
 exact (conj Bound (conj Z (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Run)))).
Qed.
End lin3e700_cross.

Module lin3e787_after.
Import Individual62 lin3r_rules lin3e115_entry lin3e137_cnt lin3e20_zone lin3e213_pair lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_cycle
 lin3e223_place lin3e223_token lin3e368_origin lin3e369_cycle lin3e36_res lin3e36_resK lin3e221_place lin3e222_child lin3e222_five lin3e222_pair
 lin3e448_cross lin3e220_choice lin3e700_cross lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Definition afterFirst n irr k t W l r mode dst :=
 let ka:=level n in let N:=cntA (S n) irr in let i:=firstIndex irr k in
 let g:=cycleRear ka i t W in let rest:=olderGap ka g r in
 let funded:=(p4 (upperP ka)<=2*Z.of_nat (afterChild ka g))%Z in
 match mode with
 | CrossOne=>False
 | CrossTwo=>slot n irr (S k) (S t) (Placed W) l r dst
 | MergeTwo=>arrival_data ka (i+2) (S t) /\
   dst=before_merge ka (i+2) (S t) W (restAt ka irr N (S (S k)) l) r
 | CrossThree=>funded /\ slot n irr (S (S k)) (S t)
    (Returned (countM ka (i+2) (S (2+t)))) l rest dst
 | CrossFour=>funded /\ slot n irr (S (S (S k))) (S (S t)) (Placed (produced ka i t)) l rest dst
 | MergeFour=>funded /\ arrival_data ka (i+6) (S (S t)) /\ dst=fourthArrival n irr k i t l r g
 end.
Theorem run_after_first n irr k nn t W l r c mode :
 let ka:=level n in let N:=cntA (S n) irr in let b:=pairBase ka irr k in
 let i:=firstIndex irr k in
 i0K ka+2<=i -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 stopSpec ka i t mode -> enables ka i t -> (2*p4 (upperP ka)<=Z.of_nat W)%Z ->
 slot n irr (S k) (S t) (Placed W) l r c ->
 exists dst,c -[tm]->* dst /\ afterFirst n irr k t W l r mode dst.
Proof.
 intros ka N b i I J F Y Test Enabled R H.
 set (z:=upperP ka). set (g:=cycleRear ka i t W). set (w:=produced ka i t).
 assert (U:S (S (sizeM ka))<=z).
 { unfold z. rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct mode.
 - exfalso. exact (Test Enabled).
 - exists c. split;[apply evstep_refl|exact H].
 - assert (E:firstIndex irr (S k)=i+2) by (unfold i,firstIndex;lia).
   assert (D:enables ka (firstIndex irr (S k)) (S t)) by (rewrite E;exact (proj1 (proj2 Test))).
   destruct (cross_placed n irr (S k) _ _ _ _ _ nn ltac:(fold N;unfold fourMore in J;lia)
     F ltac:(fold ka;unfold b,pairBase in *;lia) D H) as (Z & Run).
   rewrite E in Z,Run. eexists. split;[exact (progress_evstep _ _ _ Run)|exact (conj Z eq_refl)].
 - destruct Test as (_ & B & _).
   assert (K:3<=ka) by (unfold ka,level;lia).
   destruct (ample_guard ka _ _ _ z K B ltac:(lia) R) as (O & V).
   destruct (pay_bound ka z g K U V) as (Pay & Bound).
   unfold fourMore in J.
   assert (L1:i6K ka (pairBase ka irr (S k))=i+2) by (unfold i6K,pairBase,i,firstIndex in *;lia).
   assert (I1:i0K ka+2<=firstIndex irr (S k)) by (unfold i,firstIndex in *;lia).
   pose proof (unpack n irr (S k) _ _ _ _ _ ltac:(fold N;lia) H) as H0.
   rewrite <-L1 in B,O.
   destruct (complete_merge ka nn (pairBase ka irr (S k)) (S t) _ _ _ _ K F
    ltac:(unfold b,pairBase,i6K in *;lia) B O H0) as (_ & _ & x & P & State1).
   rewrite L1 in State1.
   pose proof (pack n irr (S k) _ _ l _ _ I1 ltac:(fold N;lia) State1) as S1.
   exists x. exact (conj (progress_evstep _ _ _ P) (conj Bound S1)).
 - destruct Test as (_ & B & C & _).
 assert (K:3<=ka) by (unfold ka,level;lia).
   destruct (ample_guard ka _ _ _ z K B ltac:(lia) R) as (O & V).
   destruct (pay_bound ka z g K U V) as (Pay & Bound).
   unfold fourMore in J.
   assert (L:forall h, k<=h -> i6K ka (pairBase ka irr h)=i+2*(h-k) /\
      pairBase ka irr h=b+2*(h-k) /\ i0K ka+2<=firstIndex irr h).
   { unfold b,pairBase,i6K,i,firstIndex in *;(clear - I b ka;lia). }
   destruct (L (S k) ltac:(lia)) as (L1 & Y1 & I1).
   destruct (L (S (S k)) ltac:(lia)) as (L2 & Y2 & I2).
   destruct (L (S (S (S k))) ltac:(lia)) as (L3 & Y3 & I3).
   replace (2*(S k-k)) with 2 in L1 by (clear;lia).
   replace (2*(S (S k)-k)) with 4 in L2 by lia.
   replace (2*(S (S (S k))-k)) with 6 in L3 by lia.
   pose proof (unpack n irr (S k) _ _ _ _ _ ltac:(fold N;lia) H) as H0.
   rewrite <-L1 in B,O.
   destruct (complete_merge ka nn (pairBase ka irr (S k)) (S t) _ _ _ _ K F ltac:(lia) B O H0) as (_ & _ & x & P & State1).
   rewrite L1 in State1.
   pose proof (pack n irr (S k) _ _ l _ _ I1 ltac:(fold N;lia) State1) as S1.
   pose proof (unpack n irr (S (S k)) _ _ _ _ _ ltac:(fold N;lia) S1) as H1.
   rewrite <-L2 in C.
   destruct (placement ka nn (pairBase ka irr (S (S k))) (S t) _ _ _ _ K F ltac:(lia) C H1) as (_ & y & Q & State2).
   rewrite L2 in State2. fold w in State2.
   pose proof (pack n irr (S (S k)) _ _ l _ _ I2 ltac:(fold N;lia) State2) as S2.
   exists y. exact (conj (progress_evstep _ _ _ (progress_trans _ _ _ _ P Q)) (conj Bound S2)).
 - destruct (finish_partial n irr k nn t W l r c z I J F Y Test U R H) as (Bound & Z & Run).
   eexists. exact (conj (progress_evstep _ _ _ Run) (conj Bound (conj Z eq_refl))).
Qed.
End lin3e787_after.

Module lin3e787_seed.
Import Individual62 lin3r_rules lin3e34_tr lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e594_prefix lin3e661_place lin3e716_rear
 lin3e221_loop lin3e257_measured lin3e259_index lin3e504_hist lin3e525_plan lin3e669_origin lin3e669_entry lin3e669_first lin3e669_place
 lin3e669_align lin3e671_law lin3e716_fields lin3e716_empty lin3e548_count lin3e578_move lin3e670_full lin3e670_initial lin3e695_law lin3e696_last
 lin3e696_law lin3e716_seed lin3e91_chain lin3e9_unit lin3e720_land lin3e786_fields.
Local Open Scope nat_scope.
Local Opaque valueAt tollL rootDate passGaps slots.
Definition first_dec k C : {rootFirst k C}+{~rootFirst k C}.
Proof.
 unfold rootFirst. cbv zeta.
 destruct (Z_le_dec (tollL (dP (lowD k 3))) (rowPrice (lowD k 3) (due k 0) C)).
 - left;left;assumption.
 - destruct (Nat.eq_dec (C mod 2) 1);
   destruct (Z_lt_dec (AP (dP (lowD k 3))) (rowPrice (lowD k 3) (due k 0) C));tauto.
Defined.
Definition full_dec k C : {rootFull k C}+{~rootFull k C} :=
 Z_le_dec (tollL (dP (lowD k 3))) (valueAt (lowD k 3) (due k 0) C (markerAt 2 C)).
(* The chain for any rear U under the root row. *)
Definition atRootB n U dst := let k:=level n in let C:=rootDate k in lin3e786_clock.arrived n C U dst /\ secondRear k C U /\ True.
Definition bottomB k U := let C:=rootDate k in let '(_,G,a,b):=slots k C in originalRear k G a b U.
Definition seedB k U :=
 let C:=rootDate k in let j:=markerAt 2 C in
 let d:=lowD k 3 in let r:=due k 0 in let B:=bottomB k U in
 if first_dec k C then (C,j,B)
 else if full_dec k C then (S C,j,paidRear d r C j B)
 else let '(_,G,_,b):=slots k C in (S C,S j,extraRear d r C j G b (U)).
Definition placedB n U c :=
 let k:=level n in let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 exists u m B R z,seedB k U=(u,m,B) /\ rootSeed k C u m B /\
 onRoot n R u z c /\ kept d r u m R z B.
Theorem place_rootB n U c :
 let k:=level n in 6<=k -> atRootB n U c -> rootCase k (rootDate k) ->
 exists dst,c -[tm]->* dst /\ placedB n U dst.
Proof.
 intros k K (Arr & Rear & _) Choice. set (C:=rootDate k) in *.
 pose proof (root_date k (lin3r_rules.le_4_6 _ K)) as F. fold C in F.
 set (d:=lowD k 3). set (r:=due k 0). set (j:=markerAt 2 C).
 destruct (landed_fields n C c _ (lin3r_rules.le_4_6 _ K) F Arr) as (G & a & b & Vis & Ord & Stock & I & At).
 fold k in Vis.
 assert (Fields:rootFields k C G a b U) by exact (conj Ord (conj Stock Rear)).
 set (B:=originalRear k G a b U).
 assert (E0:bottomB k U=B).
 { unfold bottomB. fold C. rewrite Vis. reflexivity. }
 pose proof (root_kept d r C j G a b U I) as O.
 unfold placedB,seedB. fold k C j. rewrite E0.
 destruct (first_dec k C) as [X|NotFirst].
 { exists c. split;[apply evstep_refl|].
   exists C,j,B,U,[lvOf (dP d) (saved d r C j,G,a,b)]. split;[reflexivity|]. split;[|exact (conj At O)].
   exists G,a,b,U. split;[exact Fields|]. left. exact (conj X (conj eq_refl (conj eq_refl eq_refl))). }
 assert (Z0:0<C) by (pose proof (bottom_age k C (lin3r_rules.le_4_6 _ K) F);lia).
 pose proof (proj2 (ceiling_count n (C-1) ltac:(lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 replace (S (C-1)) with C in Room by lia.
 pose proof (proj1 (bottom_ready k (lin3r_rules.le_4_6 _ K))) as V.
 destruct (first_prefix k C (lin3r_rules.le_4_6 _ K) F) as (J & Size & New & Steps).
 destruct (full_dec k C) as [X|NoPay].
 - destruct (full_last _ _ (lin3r_rules.le_4_6 _ K) X) as [X1|[P E]];[contradiction|].
   pose proof P as Price. unfold rootPays in Price. rewrite E in Price,New,Steps.
   pose proof (install_any d r C j (proj1 V) I Size Steps Price) as Act.
   pose proof (root_split n U C _ c B [(passGaps d r C j,None,None)] At (proj2 O)) as Start.
   unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
   destruct (free_up n (Fb1R (S n)) B C _ _ c Room Start Act) as (dst & Run & End).
   exists dst. split;[exact (progress_evstep _ _ _ Run)|].
   exists (S C),j,(paidRear d r C j B),B,[installed d r C j].
   split;[reflexivity|]. split;[|exact (conj End (keep_paid d r C j B New))].
   exists G,a,b,U. split;[exact Fields|]. right. left.
   exact (conj P (conj E (conj eq_refl (conj eq_refl eq_refl)))).
 - assert (X:rootEmpty k C) by (destruct Choice as [D|[D|D]];[contradiction|contradiction|exact D]).
   rewrite Vis. pose proof (phase_blank _ _ _ _ _ (proj1 Fields) (proj1 X)) as Eq. subst a.
   destruct (full_price d r C j V Size (proj2 X) (fun i L=>bottom_land k C C i (lin3r_rules.le_4_6 _ K) F (le_n _) L))
     as [Pay Next].
   destruct (extra_kept d r C j G b U (proj1 V) I Size Pay (proj1 (proj2 Fields)) Next)
      as (w & Act & Preserved).
   unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
   destruct (free_up n (Fb1R (S n)) U C _ _ c Room At Act) as (dst & Run & End).
   exists dst. split;[exact (progress_evstep _ _ _ Run)|].
   exists (S C),(S j),(extraRear d r C j G b U),U,w. split;[reflexivity|]. split;[|exact (conj End Preserved)].
   exists G,(@None N),b,U. split;[exact Fields|]. right. right.
   exact (conj X (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
Qed.
End lin3e787_seed.

Module lin3e787_visit.
(* The selected seed fixes the entire rear after the last root visit. *)
Import lin3e257_measured lin3e504_hist lin3e699_guard lin3e716_iter lin3e787_seed.
Local Open Scope nat_scope.
Definition lastRearB k U :=
 let '(u,m,base):=seedB k U in
 rearAfter (lowD k 3) (due k 0) u m (S (lastTurn k-u)) base.
End lin3e787_visit.

Module lin3e787_shift.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e9_ret lin3e20_asc lin3e20_zone lin3e223_place lin3e525_bridge lin3e526_path lin3e700_space lin3e223_cycle
 lin3e224_rear lin3e91_chain lin3e699_guard lin3e699_bound lin3e669_entry lin3e696_law lin3e671_law lin3e712_rest lin3e716_rise lin3e787_seed lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque upperP lastTurn lastRearB previousGaps.
Definition beforeShift n q rear c :=
 let k:=level n in let Fb:=Fb1R (S n) in
 let b:=20+8*q+8 in let u:=S (S (3+2*q)) in
 gates k b u /\
 exists s x Bs a R,carryData k b u s x /\ ge2 Bs /\ (2<=a)%N /\
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den R 0inf)=
   [S0]^^(N.to_nat (bigToken s x-2)) *> den (trailRuns (previousGaps k q) rear) 0inf /\
 c=Walk (freeLeft n Fb q) Bs a R.
Definition atFailureB n U c :=
 let k:=level n in let q:=lastTurn k in
 rootRear k q (lastRearB k U) /\ partialSpace n q /\
 ~ gates k (20+8*(q+2)) (3+2*(q+2)) /\ beforeShift n q (lastRearB k U) c.
(* The last visit depends only on the row at that date. In particular it
   can be the first visit at or after the root date, as it is at level four. *)
Import lin3e257_measured lin3e504_hist lin3e669_origin lin3e669_first lin3e695_base lin3e696_room lin3e699_close lin3e716_iter lin3e716_rear
 lin3e716_seed lin3e716_turn.
Local Opaque rootDate.
Local Transparent lastRearB.
Theorem visit_now n q m R z B c :
 let k:=level n in let d:=lowD k 3 in let r:=due k 0 in
 lin3e502_date.first_date k<=q -> canKeep d r q m -> onRoot n R q z c -> kept d r q m R z B ->
 exists dst,c -[tm]->+ dst /\ beforeShift n q (putRear d r q m B) dst.
Proof.
 intros k d r Lq (M & Fit & Force & Digit & Land) At I.
 assert (K:4<=k) by (unfold k,level;lia).
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 destruct (lin3e716_turn.turn_kept _ _ _ _ _ _ _ V Rap L Land I M Fit Force Digit) as (Y & pre & T1 & post & Eq & W & Solid & Out).
 pose proof (lin3e669_first.root_split n R q z c Y pre At Eq) as H.
 rewrite (bottom_cash k q K),lin3e525_plan.amount_at in W.
 change (lin3e41_tow.dP (lowD k 3)) with (upperP k) in W,Out. unfold lin3e669_entry.onRoot in H.
 pose proof H as A. unfold lin3h05_origin.freeAt in A. rewrite (lin3h05_origin.free_mature false n _ _ q _ _ Lq) in A.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A))))) as Next.
 destruct (lin3e526_path.free_up _ _ _ _ _ _ H) as (s & x & X & C & J & U & ->).
 fold k in U.
 specialize (W (Z.of_N (bigToken s x)) X s x J eq_refl ltac:(lia)).
 rewrite N2Z.id in W.
 destruct (W (lin3e526_path.freeLeft n (Fb1R (S n)) q)) as (Bs & b & R0 & Run & Ge & Bb & Gap).
 unfold denZ in Gap. rewrite Out in Gap.
 eexists. split;[exact Run|]. split;[exact Next|].
 exists s,x,Bs,b,R0. exact (conj C (conj Ge (conj Bb (conj Gap eq_refl)))).
Qed.
(* Start from any saved row. The number of earlier visits is q-u. *)
Theorem visits_to_shift n u m B R z c :
 let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=due k 0 in
 6<=k -> u<=q -> (forall t,canKeep d r (u+t) (savedCount d r u m t)) ->
 onRoot n R u z c -> kept d r u m R z B ->
 exists dst,c -[tm]->+ dst /\ beforeShift n q (rearAfter d r u m (S (q-u)) B) dst.
Proof.
 intros k q d r K U Ready Start Old. set (t:=q-u).
 assert (D:u+t=q) by (unfold t;lia).
 destruct (bottom_ready k (lin3r_rules.le_4_6 _ K)) as [V Rap].
 destruct (run_kept (onRoot n) d r u m R z c B q t (root_split n)
   (root_walker n K) V Rap (root_lined k (lin3r_rules.le_4_6 _ K)) Ready Start Old ltac:(lia))
   as (T & w & mid & Path & At & I).
 pose proof (Ready t) as Pay. rewrite D in Pay,At,I.
 destruct (visit_now n q _ _ _ _ mid (proj1 (room_to_cross n K)) Pay At I) as (dst & Run & End).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Path Run)|].
 cbn [rearAfter]. rewrite D. exact End.
Qed.
Theorem root_failureB n U c :
 let k:=level n in 6<=k -> rootCase k (rootDate k) -> atRootB n U c ->
 exists dst,c -[tm]->+ dst /\ atFailureB n U dst.
Proof.
 intros k K Choice A. set (C:=rootDate k) in *. set (q:=lastTurn k).
 destruct (place_rootB _ _ _ K A Choice) as (y & Begin & u & m & B & R & z & Eq0 & Seed & Start & Old).
 fold k C in Eq0,Seed.
 pose proof (root_date k (lin3r_rules.le_4_6 _ K)) as F.
 destruct (seed_ready k C u m B (lin3r_rules.le_4_6 _ K) F Seed) as [Range Ready].
 pose proof (room_past k C K F). pose proof (proj1 (turn_spec k K)).
 assert (J:u<q) by (unfold q;lia).
 destruct (visits_to_shift n u m B R z y K (Nat.lt_le_incl _ _ J) Ready Start Old) as (dst & Run & At).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Begin Run)|].
 unfold atFailureB. fold k q. unfold lastRearB. rewrite Eq0.
 pose proof (room_to_cross n K) as Room. fold k q in Room.
 split;[exists u,m,B;exact (conj Seed (conj J eq_refl))|].
 split;[exact Room|]. split;[|exact At].
 intro Bad. pose proof (proj1 Room) as L. fold k in L.
 pose proof (proj1 (gates_exact k (lastTurn k) (lin3r_rules.le_4_6 _ K) ltac:(lia)) Bad) as E.
 rewrite (proj1 (proj2 (turn_spec k K))) in E. discriminate.
Qed.
End lin3e787_shift.

Module lin3e787_pair.
Import Individual62 lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e502_date lin3e526_path lin3r_round lin3w_wipe
 lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3e700_space lin3b2_rle lin3e221_blocks lin3e223_token lin3e91_chain
 lin3e712_rest lin3e787_shift lin3e787_stop lin3e787_first lin3e787_after lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque previousGaps afterFirst.
Definition pairSite n q rear mode dst :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let b:=20+8*q+8 in let u:=S (S (3+2*q)) in
 let out:=den (trailRuns (previousGaps ka q) rear) 0inf in
 gates ka b u /\ exists s m,carryData ka b u s m /\
 let w:=lowerGap ka j d (bigToken s m) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 afterFirst n false k d w (Lres (S n) (Fb1R (S n))) out mode dst.
Theorem reach_pair n Q rear c mode :
 let ka:=level n in let j:=20+8*(Q+2) in let d:=3+2*(Q+2) in
 partialSpace n Q -> stopSpec ka j d mode -> enables ka j d ->
 beforeShift n Q rear c -> exists dst,c -[tm]->+ dst /\ pairSite n Q rear mode dst.
Proof.
 intros ka j d (L & Count & F) Test B (A & s & m & Bs & a & R & C & G & Ge & Gap & ->).
 fold ka in L,F,A,C,Gap.
 set (Fb:=Fb1R (S n)) in *.
 set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
 set (b:=i+8) in *. set (u:=S (S t)) in *.
 assert (H:i0K ka+4<=firstIndex false k).
 { apply correct_date in L. unfold firstIndex,origin,k,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 assert (E:nextEight b=firstIndex false k) by (unfold nextEight,b,i,firstIndex,k,origin;lia).
 assert (D:twoExtra u=d) by (unfold twoExtra,u,t,d;lia).
 assert (J:j=nextEight b) by (unfold j,nextEight,b,i;lia).
 rewrite J,<-D in B,Test.
 rewrite E in Test.
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a-2)) _) in Gap.
 destruct (place_first n false k _ b u (Lres (S n) Fb) _ s m (repeat Tp (S (N.to_nat (a-2)))) Bs _
    H E Count F (le_n _) A B C eq_refl G Gap)
   as (Bound & mid & Run & Placed).
 rewrite E in Bound,Placed,B.
 destruct (run_after_first n false k _ (twoExtra u) _ _ _ _ mode ltac:(fold ka;lia) Count F (le_n _)
   Test B Bound Placed) as (dst & Move & End).
 exists dst. split.
 - refine (progress_evstep_trans _ _ _ _ _ Move).
   unfold Walk. rewrite (lin3e526_path.regular_left n Fb Q L). fold ka i t k.
   unfold lin3w_wipe.CHr in Run.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a-2))) [] (den R 0inf)) as V.
   rewrite app_nil_r in V. rewrite V in Run.
   replace (N.to_nat a) with (S (S (N.to_nat (a-2)))) by lia. exact Run.
 - split;[exact A|]. exists s,m. split;[exact C|]. fold ka k d. rewrite <-D. exact (conj Bound End).
Qed.
End lin3e787_pair.

Module lin3e787_site.
Import lin3e221_loop lin3r_rules lin3e700_space lin3e699_guard lin3e696_law lin3e671_law lin3e716_rise lin3e787_seed lin3e787_visit lin3e221_blocks
 lin3e787_shift lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRearB pairSite beforeShift.
Definition selected n q rear mode dst :=
 match mode with
 | CrossOne=>beforeShift n q rear dst
 | _=>pairSite n q rear mode dst
 end.
Theorem select_pair n q rear c mode :
 let k:=level n in let j:=20+8*(q+2) in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec k j d mode -> beforeShift n q rear c ->
 exists dst,c -[tm]->* dst /\ selected n q rear mode dst.
Proof.
 intros k j d Room Test A.
 assert (Next:mode=CrossOne \/ enables k j d).
 { destruct mode;[left;reflexivity| | | | |];right;try exact (proj1 Test).
   exact (proj1 (proj1 Test)). }
 destruct Next as [->|Next].
 - exists c. exact (conj (evstep_refl _ _) A).
 - destruct (reach_pair n q rear c mode Room Test Next A) as (dst & P & End).
   exists dst. split;[exact (progress_evstep _ _ _ P)|].
   destruct mode;try exact End. exfalso. exact (Test Next).
Qed.
Definition siteB n U dst :=
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 rootRear k q (lastRearB k U) /\
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) mode /\
 selected n q (lastRearB k U) mode dst.
Theorem root_siteB n U c :
 let k:=level n in 6<=k -> rootCase k (rootDate k) -> atRootB n U c ->
 exists dst,c -[tm]->+ dst /\ siteB n U dst.
Proof.
 intros k K Choice H.
 destruct (root_failureB n U c K Choice H) as (mid & Run & Rear & Room & _ & At).
 pose proof (stop_exact k _ K eq_refl) as Which.
 destruct (select_pair _ _ _ _ _ Room Which At) as (dst & P & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run P)|].
 exact (conj Rear (conj Which End)).
Qed.
End lin3e787_site.

Module lin3e450_amount.
Import lin3e83_law lin3e35_kap lin3e92_inv lin3e220_merge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma wide_Y k i j : (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
  28*Yq k i j < 2^pK k -> wide_band k i j.
Proof. intros K J E. exact (lin3e134_tok.Price.wide k i j K J E). Qed.
End lin3e450_amount.

Module lin3f15_child.
Import lin3b2_rle lin3e20_zone lin3e213_pair lin3e222_pair lin3e223_place lin3e35_kap lin3f01_enter lin3e77_real lin3e136_foldv lin3e731_render
 lin3e51_wakef lin3e93_sweep.
Local Open Scope nat_scope.
Lemma older_item k g Rr :
 den (olderRuns k g Rr) 0inf=itemV (Bword (PK k) (N.of_nat g)) (den Rr 0inf).
Proof.
 rewrite older_runs. unfold olderGap,sizeM.
 replace (PEof (PK k)) with (S (2*PK k+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia.
 unfold Bword,asItem. cbn. rewrite Nat2N.id. reflexivity.
Qed.
Definition rearPrice k cr :=
 bchk (2*PK k+3) (N.of_nat cr)=true /\
 (p4 (upperP k)<=Z.of_N (N.of_nat cr-bneed (2*PK k+3))<=64*p4 (upperP k))%Z.
End lin3f15_child.

Module lin3f16_gates.
Import lin3e223_cycle lin3e502_date lin3e699_guard lin3e699_bound.
Local Open Scope Z_scope.
Local Opaque lastTurn.
Lemma previous_gates k q :
 (6<=k)%nat -> lastTurn k=q -> (first_date k<=q)%nat ->
 gates k (20+8*q+8) (S (S (3+2*q))).
Proof.
 intros K <- F. set (q:=lastTurn k) in *.
 destruct (turn_spec k K) as (L & _ & Ok). fold q in L,Ok.
 pose proof (proj2 (gates_exact k (q-1) (lin3r_rules.le_4_6 _ K) ltac:(lia)) (Ok (q-1)%nat ltac:(lia))) as G.
 replace (20+8*(q-1+2))%nat with (20+8*q+8)%nat in G by lia.
 replace (3+2*(q-1+2))%nat with (S (S (3+2*q))) in G by lia. exact G.
Qed.
End lin3f16_gates.

Module lin3f16_price.
Import lin3e0_fastphi lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e42_fast lin3e223_place lin3e237_value lin3e105_skel
 lin3e123_chk lin3e724_tok lin3e724_save lin3e229_hit lin3e288_reserve lin3e227_upper lin3e221_blocks lin3e221_full lin3e223_cycle lin3e223_token
 lin3e224_rear lin3e224_balance lin3e703_open lin3e703_balance lin3e92_inv lin3e92_crossz lin3e35_wok lin3e11_inv lin3e115_entry lin3f14_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma merged_rem k i t :
 (3<=k)%nat -> mergeOK k i t ->
 let x:=remT k i (2+t) in 0<=x /\ 4*x<=4^Z.of_nat (PK k) /\ x mod 4=1.
Proof.
 intros K ((V & C) & Vh & B) x.
 destruct (remT_range k K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia) C) as (A1 & _).
 unfold bandR in B. apply Z.leb_le in B. fold x in A1,B.
 fold x in A1,B. split;[lia|]. split;[lia|].
 exact (lin3e492_rem.rem_four k i (2+t) K ltac:(lia) ltac:(unfold expOK,valOKh in *;lia)).
Qed.
Lemma enabled_rem k i t :
 (3<=k)%nat -> enables k i t ->
 let x:=remT k i (2+t) in 0<=x<=8*4^Z.of_nat (PK k).
Proof.
 intros K (V & C) x.
 destruct (remT_range k K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia) C) as (A1 & A2).
 fold x in A1,A2.
 pose proof (AP_top (PK k) ltac:(unfold PK;lia)) as T.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in T,A2 by lia. lia.
Qed.
Theorem carried_token k i t s m :
 (3<=k)%nat -> gates k i t -> carryData k i t s m ->
 let z:=Z.of_N (bigToken s m)-2 in
 4*p4 (upperP k)<=z<=32*p4 (upperP k) /\ z mod 4=3.
Proof.
 intros K G C z.
 pose proof (ordinary_gates k i t K G) as CG.
 destruct (base_data k i t s m K CG C) as (_ & Eq & _).
 destruct (base_rem k i t K (proj1 CG)) as (B1 & B2 & B3).
 destruct G as (_ & M2 & E3 & M4).
 destruct (merged_rem k _ _ K M2) as (b0 & b1 & b2).
 pose proof (enabled_rem k _ _ K E3) as c0.
 destruct (merged_rem k _ _ K M4) as (x0 & x1 & x2).
 change (2+S t)%nat with (S (2+t)) in *. change (2+S (S t))%nat with (S (S (2+t))) in *.
 rewrite B1 in b0,b1,b2. rewrite B2 in c0. rewrite B3 in x0,x1,x2.
 set (x:=remT k i (2+t)) in *.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (scale_four k K) as M.
 pose proof (contact_line (PK k) _ _ _ (15*(z-4)) R M b0 b1 c0 ltac:(split;[exact x0|lia])) as Q.
 cbv zeta in Q. destruct Q as (Low & High & Dig).
 - unfold z. replace (Z.of_N (bigToken s m)-2-4) with (Z.of_N (bigToken s m)-6) by lia.
   rewrite Eq. unfold outputPsi,outputMass,deltaIn,hitCost,tollL,pc3. ring.
 - split;[split|exact (Dig z eq_refl ltac:(lia))].
   + exact (rich_line (PK k) _ z R x0 x1 ltac:(lia)).
   + change (Pnx (PK k)) with (upperP k) in High. lia.
Qed.
Import lin3e723_word lin3e131_tgw lin3e51_wakef lin3e213_pair lin3e220_choice lin3f15_child lin3e93_sweep.
Lemma word_cost P :
 (P mod 4=0)%nat ->
 let h:=Z.of_N (bneed (2*P+3)) in let A:=4^Z.of_nat P in
 0<=h<=1024*(A*A) /\ h mod 4=0.
Proof.
 intros D h A. unfold h. rewrite bneed_Z,LpF_eq.
 pose proof (pow4_L (2*P+3)) as E.
 replace (Z.of_nat (S (2*P+3))) with (4+(Z.of_nat P+Z.of_nat P)) in E by lia.
 rewrite !Z.pow_add_r in E by lia.
 change (4^4) with 256 in E. pose proof (LpN_lin (2*P+3)). unfold A. split;[split;lia|].
 apply Nat.mod_divide in D;[|lia]. destruct D as [w ->]. lia.
Qed.
Lemma rear_price_range k j d X :
 (3<=k)%nat -> richToken (PK k) (Z.of_N X-2) ->
 enables k j d -> enables k (j+2) (S d) ->
 let cr:=cycleRear k j d (lowerGap k j d X) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof.
 intros K ((T1 & T2) & T3) M1 M2 cr.
 set (z:=Z.of_N X-2) in *.
 destruct (enabled_rem _ _ _ K M1) as (a0 & a1).
 destruct (enabled_rem _ _ _ K M2) as (b0 & b1).
 change (Pnx (PK k)) with (upperP k) in T1,T2.
 set (a:=remT k j (2+d)) in *. set (b:=remT k (j+2) (2+S d)) in *.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (scale_four k K) as M. pose proof (proj1 R) as L.
 pose proof (A_big _ L) as A. pose proof (lin3e213_train.four_pos (upperP k)) as Y.
 assert (Hold:hold (PK k) (Z.to_N z) a=N.of_nat (lowerGap k j d X)).
 { unfold hold,gz,tollL,lowerGap. rewrite Z2N.id by lia.
   rewrite (KR_R _ L),(UK_R _ L). unfold z,a. lia. }
 assert (Saved:save (PK k) (Z.to_N z) a b=N.of_nat cr).
 { unfold save. rewrite Hold. unfold cr,cycleRear,residueM,lin3e220_branches.remain,signedM,
     lin3e220_merge.billM,lin3e212_merge.debit,sizeM,PEof.
   replace (2*PK k+4)%nat with (2*S (PK k)+2)%nat by lia.
   change (2+S d)%nat with (S (2+d)) in b. unfold b. lia. }
 destruct (save_costed (PK k) a b z _ R M a0 a1 ltac:(lia) ltac:(change (5*p4 (upperP k)<=4*z<=128*p4 (upperP k) /\ z mod 4=3);lia)
   (word_cost (PK k) M)) as (Pr & Digit).
 rewrite Saved in Pr,Digit. change (Pnx (PK k)) with (upperP k) in Pr.
 split;[split|exact Digit].
 - apply bchk_fz;[exact (child_length _ (proj1 (proj2 R)))|lia|lia].
 - lia.
Qed.
(* the rear price at any gate pair: (bi,ui) made the token, (j,d) is the stop *)
Theorem rear_price_at k bi ui j d s mm :
 (3<=k)%nat -> gates k bi ui -> carryData k bi ui s mm -> baseGates k j d ->
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof.
 intros K G C (A & B & _).
 exact (rear_price_range _ _ _ _ K (carried_token _ _ _ _ _ K G C) (proj1 A) (proj1 B)).
Qed.
End lin3f16_price.

Module lin3xm9_tail.
(* A crossing that stops: from the slot h where the trail has t turns behind it to the finished trail, for either origin and any added pairs.
   j, d: the pair in front of which the turn was refused. The closing gap g and the rear R come from the slot (placed or returned). *)
Import lin3r_rules lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e308_test lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv
 lin3e83_law lin3f01_enter lin3e221_blocks lin3e224_class lin3h94_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem tail_slot o n nn j d h t g R l c :
 let ka:=level n in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex o h -> fitsK ka nn -> a<=nn -> 1<=t -> 2*h+4<=cntA (S n) o ->
 largeExp ka j d -> 4*j+8*t<=4*firstIndex o h+8*d -> ~enables ka (firstIndex o h) t ->
 (valOKh ka i (t+1) -> (L6K ka<=g)%N /\ TrL ka a t g [] R (restAt ka o (cntA (S n) o) h l) c) ->
 (expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z -> (L6K ka<=g)%N -> lin3v09_head.tailRoom o n h i t g) ->
 exists dst,c -[tm]->* dst /\ (L6K ka<=g)%N /\ tailAtO o n l h a t g R dst.
Proof.
 intros ka a i I F A T N Lg Sum Bad Enter Rm. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_indexO ka o h I) as (A4 & X & _ & Ei). fold a in A4,X,Ei. fold i in Ei.
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as V.
 assert (V1:valOKh ka i (t+1)) by (replace (t+1) with (2+(t-1)) by (clear - T;lia);apply V;clear - Sum Ei T;lia).
 assert (Ex:expOK i (2+t)) by (unfold largeExp in Lg;unfold expOK;clear - Lg Sum Ei;lia).
 rewrite <-Ei in Bad. pose proof (lin3f01_enter.cross_fail ka i t K ltac:(apply V;rewrite Ei;exact Sum) Ex Bad) as Price.
 destruct (Enter V1) as (Pay & Start).
 destruct (lin3v09_head.cross_core o n l h a t g R c A4 T X N Ex Price (Rm Ex Price Pay) Pay Start) as (dst & Run & End).
 exists dst. exact (conj Run (conj Pay End)).
Qed.
End lin3xm9_tail.

Module lin3f01_site.
Import lin3e221_loop lin3r_rules lin3r_round lin3k_phi lin3b2_rle lin3e9_inv lin3e20_zone lin3e699_guard lin3e712_rest lin3e37_lean lin3e137_cnt
 lin3e220_choice lin3e221_full lin3e222_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e224_rear lin3e221_blocks lin3e308_gate lin3e308_test
 lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e450_trail lin3e502_date lin3e525_relay lin3e700_space lin3e703_open
 lin3e703_balance lin3e704_size lin3e704_hidden lin3e787_after lin3e787_site lin3e450_amount lin3e548_count lin3e699_bound lin3e92_crossz lin3e96_ind
 lin3e526_path lin3e224_class lin3e91_chain lin3e787_stop lin3e787_shift lin3e787_pair lin3f01_trail lin3f01_enter lin3v09_head lin3e326_convert lin3e450_end
 lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque upperP lastTurn previousGaps trainRuns olderRuns trailIndex tailAt headFits.
Definition tailData n q rear mode (h a t:nat) (g:N) (R:list run) :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let b:=20+8*q+8 in let u:=S (S (3+2*q)) in
 let O:=trailRuns (previousGaps ka q) rear in
 a=trailIndex ka h /\
 exists s m,carryData ka b u s m /\
 let w:=lowerGap ka j d (bigToken s m) in
 let cr:=cycleRear ka j d w in
 match mode with
 | CrossOne=>h=k /\ t=d /\ g=(bigToken s m-2)%N /\ R=O
 | CrossTwo=>h=S k /\ t=S d /\ g=N.of_nat (6*Lp (PK ka)) /\ R=trainRuns (PK ka) w O
 | CrossThree=>h=S (S k) /\ t=S d /\
    g=N.of_nat (countM ka (j+2) (S (2+d))+3) /\ R=olderRuns ka cr O
 | CrossFour=>h=S (S (S k)) /\ t=S (S d) /\ g=N.of_nat (6*Lp (PK ka)) /\
    R=trainRuns (PK ka) (produced ka j d) (olderRuns ka cr O)
 | MergeTwo=>h=S (S k) /\ t=S d /\
    g=N.of_nat (countM ka (j+2) (2+S d)+3) /\
    den R 0inf=frozenM ka (j+2) (S d) w (den O 0inf)
 | MergeFour=>False
 end.
Definition tailSite n q rear mode dst :=
 exists h a t g R,tailData n q rear mode h a t g R /\ (L6K (level n)<=g)%N /\
 tailAt n (Lres (S n) (Fb1R (S n))) h a t g R dst.
Definition tailGuard n q mode :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 match mode with
 | CrossOne=>headFits n k d
 | CrossTwo=>headFits n (S k) (S d)
 | CrossThree=>headFits n (S (S k)) (S d)
 | CrossFour=>headFits n (S (S (S k))) (S (S d))
 | MergeTwo=>(28*lin3e308_gate.amount ka (j+2) (S d)<2^pK ka)%Z
 | MergeFour=>False
 end.
Lemma room_more k i t g g' : (g<=g')%N -> exactRoom k i t g -> exactRoom k i t g'.
Proof. unfold exactRoom. intros L H. lia. Qed.
(* The same with either kind of room behind the first turn of a crossing tail: its plan leaves two counts free, or the smallest gap pays the exact token. *)
Definition roomGuard n q mode :=
 let ka:=level n in let k:=18+4*q in let d:=3+2*(q+2) in
 match mode with
 | CrossTwo=>headFits n (S k) (S d) \/ exactRoom ka (i0K ka+(trailIndex ka (S k)-2)) (S d) (L6K ka)
 | CrossThree=>headFits n (S (S k)) (S d) \/ exactRoom ka (i0K ka+(trailIndex ka (S (S k))-2)) (S d) (L6K ka)
 | CrossFour=>headFits n (S (S (S k))) (S (S d)) \/ exactRoom ka (i0K ka+(trailIndex ka (S (S (S k)))-2)) (S (S d)) (L6K ka)
 | _=>tailGuard n q mode
 end.
Lemma guard_room n q mode : tailGuard n q mode -> roomGuard n q mode.
Proof. destruct mode;intro H;try exact H;left;exact H. Qed.
Lemma turn_facts n q :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 partialSpace n q ->
 3<=ka /\ j=20+8*(q+2) /\ largeExp ka j d /\ i0K ka+4<=firstIndex false k /\
 fitsK ka (pairBase ka false k+10) /\ 2*k+8<=cntA (S n) false.
Proof.
 intros ka k j d (L & Count & F). fold ka in L,F. fold k in Count,F.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (J:j=20+8*(q+2)) by (unfold j,firstIndex,origin,k;lia).
 split;[exact K|]. split;[exact J|]. split.
 { rewrite J. apply current_range. apply correct_date. apply correct_date in L. lia. }
 split.
 { apply correct_date in L. unfold firstIndex,origin,k,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 split;[exact F|]. unfold fourMore in Count. lia.
Qed.
Lemma index_facts ka k x :
 i0K ka+4<=firstIndex false k ->
 i0K ka+4<=firstIndex false (k+x) /\
 4<=trailIndex ka (k+x) /\
 firstIndex false (k+x)=i0K ka+trailIndex ka (k+x) /\
 i0K ka+(trailIndex ka (k+x)-2)+2=firstIndex false k+2*x /\
 trailIndex ka (k+x)=pairBase ka false k+2+2*x.
Proof.
Local Transparent trailIndex.
unfold trailIndex,pairBase,firstIndex,origin. lia.
Local Opaque trailIndex.
Qed.
(* The tail at a stop, for every kind of stop that ends in a refused crossing: h - (18+4q) pairs were added since date q. *)
Theorem crossed n q rear mode h t g R c :
 let ka:=level n in let k:=18+4*q in let d:=3+2*(q+2) in let a:=trailIndex ka h in let i:=i0K ka+(a-2) in
 partialSpace n q -> k<=h<=k+3 -> 2*h+4<=cntA (S n) false -> 1<=t -> t+k<=h+d -> ~enables ka (firstIndex false h) t ->
 (forall nn,i0K ka+4<=firstIndex false h -> fitsK ka nn -> a<=nn -> valOKh ka i (t+1) ->
  (L6K ka<=g)%N /\ lin3e108_l1s.TrL ka a t g [] R (restAt ka false (cntA (S n) false) h (Lres (S n) (Fb1R (S n)))) c) ->
 (expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z -> (L6K ka<=g)%N -> headFits n h t \/ exactRoom ka i t g) ->
 tailData n q rear mode h a t g R ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear mode dst.
Proof.
 intros ka k d a i Room H N T Sum Bad Enter Rm Data.
 destruct (turn_facts n q Room) as (_ & _ & E & I0 & F & _). fold ka k d in E,I0,F.
 destruct (index_facts ka k (h-k) I0) as (I1 & _ & X & _ & Ea). replace (k+(h-k)) with h in I1,X,Ea by (clear - H;lia). fold a in X,Ea.
 assert (A:a<=pairBase ka false k+10) by (clear - Ea H;lia).
 destruct (lin3xm9_tail.tail_slot false n _ _ _ h t g R _ c I1 F A T N E ltac:(unfold firstIndex,origin;clear - H Sum;lia) Bad (Enter _ I1 F A) Rm)
  as (dst & Run & Pay & End).
 exists dst. split;[exact Run|]. exists h,a,t,g,R. exact (conj Data (conj Pay End)).
Qed.
(* the token of the shift itself is the closing gap: it always has the room (lin3x75_room.room_token) *)
Theorem tail_one_any n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossOne ->
 beforeShift n q rear c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossOne dst.
Proof.
 intros ka Room Test (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 destruct (turn_facts n q Room) as (K & J & _ & I0 & _ & Count). pose proof (proj1 Room) as L.
 fold ka in K,J,I0,L,A,C,Gap |- *.
 set (d:=3+2*(q+2)) in *. rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 destruct (index_facts ka (18+4*q) 0 I0) as (_ & A4 & _ & Ei & _). rewrite Nat.add_0_r in A4,Ei.
 destruct (lin3f16_price.carried_token ka _ _ s x K A C) as ((T1 & _) & _).
 assert (Eg:(4*p4 (upperP ka)<=Z.of_N (bigToken s x-2))%Z) by (rewrite N2Z.inj_sub;[exact T1|unfold bigToken;lia]).
 pose proof (lin3e213_train.four_pos (upperP ka)) as Fp.
 apply (crossed n q rear CrossOne (18+4*q) d (bigToken s x-2)%N (trailRuns (previousGaps ka q) rear) _ Room ltac:(lia) ltac:(lia) ltac:(unfold d;lia)
   ltac:(unfold d;lia) Test).
 - intros nn I1 F Ea V. fold ka in I1,F,Ea,V |- *. set (i:=i0K ka+(trailIndex ka (18+4*q)-2)) in *.
   assert (Cap:(capK ka<=tokJ ka i (d+1))%Z).
   { destruct A as (_ & _ & _ & (En & _)).
     replace (20+8*q+8+6) with i in En by lia. exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d;lia))). }
   split;[exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K A) C)))|].
   assert (Ec:freeLeft n (Fb1R (S n)) q=
     ls (restAt ka false (cntA (S n) false) (18+4*q) (Lres (S n) (Fb1R (S n)))) (btoks (blocks ka i d))).
   { rewrite (lin3e526_path.regular_left n (Fb1R (S n)) q L). fold ka.
     replace (20+8*q+8+6) with i by lia. replace (S (S (S (S (3+2*q))))) with d by (unfold d;lia). reflexivity. }
   rewrite Ec. exact (hidden_trail ka nn _ d _ _ _ Bs a0 R0 K F (conj A4 Ea) ltac:(unfold d;lia) V Cap G Ge Gap).
 - intros Ex Price _. right. apply (lin3x75_room.room_token ka _ d _ K ltac:(unfold d;lia) Ex Price). fold ka. clear - Eg Fp;lia.
 - split;[reflexivity|]. exists s,x. split;[exact C|]. repeat split;reflexivity.
Qed.
Theorem tail_two n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossTwo ->
 roomGuard n q CrossTwo -> pairSite n q rear CrossTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossTwo dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & _ & After). destruct (turn_facts n q Room) as (_ & J & _ & _ & _ & Count).
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & Bad).
 cbv beta iota zeta delta [afterFirst] in After.
 eapply (crossed n q rear CrossTwo (S (18+4*q)) (S (3+2*(q+2))) _ _ c Room ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - replace (firstIndex false (S (18+4*q))) with (firstIndex false (18+4*q)+2) by (unfold firstIndex;lia). exact Bad.
 - intros nn I1 F Ea V. exact (placed_trail n _ _ _ _ _ c nn I1 F Ea (le_n_S _ _ (Nat.le_0_l _)) V After).
 - intros _ _ P0. destruct Guard as [G|G];[left;exact G|right;exact (room_more _ _ _ _ _ P0 G)].
 - split;[reflexivity|]. exists s,m. split;[exact C|]. repeat split;reflexivity.
Qed.
(* from the pair's place to the trail for CrossThree with the room asked in CrossThree's own closing gap g = countM + 3 (the gap tailData delivers),
   instead of the six-gap of roomGuard above. *)
Definition threeRoom n q :=
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 headFits n (S (S k)) (S d) \/
 exactRoom ka (i0K ka+(trailIndex ka (S (S k))-2)) (S d) (N.of_nat (lin3e220_choice.countM ka (j+2) (S (2+d))+3)).
Theorem tail_three_strip n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossThree ->
 threeRoom n q -> pairSite n q rear CrossThree c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossThree dst.
Proof.
 intros ka Room Test Guard (A & s & m & C & _ & After). destruct (turn_facts n q Room) as (_ & J & _ & _ & _ & Count).
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & _ & Bad).
 cbv beta iota zeta delta [afterFirst] in After. destruct After as (_ & After). rewrite <-older_runs in After.
 eapply (crossed n q rear CrossThree (S (S (18+4*q))) (S (3+2*(q+2))) _ _ c Room ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - replace (firstIndex false (S (S (18+4*q)))) with (firstIndex false (18+4*q)+4) by (unfold firstIndex;lia). exact Bad.
 - intros nn I1 F Ea V. exact (returned_trail n _ _ _ _ _ c nn I1 F Ea (le_n_S _ _ (Nat.le_0_l _)) V After).
 - intros _ _ _. exact Guard.
 - split;[reflexivity|]. exists s,m. split;[exact C|]. repeat split;reflexivity.
Qed.
Theorem tail_three n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossThree ->
 roomGuard n q CrossThree -> pairSite n q rear CrossThree c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossThree dst.
Proof.
 intros ka Room Test Guard Site. apply (tail_three_strip n q rear c Room Test);[|exact Site].
 destruct Guard as [G|G];[left;exact G|right]. destruct Site as (_ & s & m & _ & _ & After).
 cbv beta iota zeta delta [afterFirst] in After. destruct After as (_ & _ & _ & _ & M & _).
 exact (room_more _ _ _ _ _ (ample_trail _ _ (proj1 (turn_facts n q Room)) M) G).
Qed.
Theorem tail_four n q rear c :
 let ka:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossFour ->
 roomGuard n q CrossFour -> pairSite n q rear CrossFour c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear CrossFour dst.
Proof.
 intros ka Room Room2 Test Guard (A & s & m & C & _ & After). destruct (turn_facts n q Room) as (_ & J & _).
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & _ & _ & Bad).
 cbv beta iota zeta delta [afterFirst] in After. destruct After as (_ & After). rewrite <-older_runs in After.
 eapply (crossed n q rear CrossFour (S (S (S (18+4*q)))) (S (S (3+2*(q+2)))) _ _ c Room ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - replace (firstIndex false (S (S (S (18+4*q))))) with (firstIndex false (18+4*q)+6) by (unfold firstIndex;lia). exact Bad.
 - intros nn I1 F Ea V. exact (placed_trail n _ _ _ _ _ c nn I1 F Ea (le_n_S _ _ (Nat.le_0_l _)) V After).
 - intros _ _ P0. destruct Guard as [G|G];[left;exact G|right;exact (room_more _ _ _ _ _ P0 G)].
 - split;[reflexivity|]. exists s,m. split;[exact C|]. repeat split;reflexivity.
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
 { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(clear;lia) ltac:(unfold pK;(clear - ka;lia))). clear - A4 H0 P160 a d ka;lia. }
 destruct (finish_cross n l (S (S k)) a (S d) _ Rt _ A4 ltac:(clear - d;lia) X ltac:(clear - Count k;lia) Ex Price Fits Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exists (S (S k)),a,(S d). eexists. exists Rt. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;try reflexivity. symmetry. exact H.
Qed.
Theorem tail_merge n q rear c :
 let ka:=level n in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 tailGuard n q MergeTwo -> pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear MergeTwo dst.
Proof.
 intros ka Room Test Guard Site. apply (tail_merge_full n q rear c Room Test);[|exact Site].
 destruct (turn_facts n q Room) as (K & _ & E & _).
 assert (V2:valOKh ka (firstIndex false (18+4*q)+2) (2+S (3+2*(q+2)))) by (apply (four_valid _ _ _ E);lia).
 destruct Site as (_ & s & m & _ & _ & After). cbv beta iota zeta delta [afterFirst] in After.
 exact (wide_full ka _ _ K V2 (wide_Y ka _ _ K (le_n_S _ _ (le_n_S _ _ (Nat.le_0_l _))) (valOKh_exp ka K _ _ V2) Guard) (proj1 After)).
Qed.
Theorem selected_tail n q rear mode c :
 let ka:=level n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false ->
 stopSpec ka (20+8*(q+2)) (3+2*(q+2)) mode -> roomGuard n q mode ->
 selected n q rear mode c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear mode dst.
Proof.
 intros ka Room Room2 Test Guard Site. destruct mode;cbn [selected] in Site.
 - exact (tail_one_any n q rear c Room Test Site).
 - exact (tail_two n q rear c Room Test Guard Site).
 - exact (tail_merge n q rear c Room Test Guard Site).
 - exact (tail_three n q rear c Room Test Guard Site).
 - exact (tail_four n q rear c Room Room2 Test Guard Site).
 - destruct Guard.
Qed.
Lemma last_room n :
 let k:=level n in 6<=k -> 2*(18+4*lastTurn k)+12<=cntA (S n) false.
Proof.
 intros k K. destruct (turn_spec k K) as (L & _ & B).
 pose proof (charge_late k _ (B (lastTurn k-1) ltac:(lia))) as U.
 pose proof (stack_size n) as A. fold k in A.
 pose proof (psize k ltac:(lia)) as P. unfold pK in *. lia.
Qed.
End lin3f01_site.

Module lin3f01_guard.
Import lin3e83_law lin3e787_stop lin3e699_pin.
Local Open Scope nat_scope.
Local Opaque measured.
Definition tailArith k q mode :=
 let y:=measured k q in let a:=(2^pK k)%Z in
 match mode with
 | CrossOne=>(1021*a<=1280*y \/ 4*a<=15*y)%Z
 | CrossTwo=>(a<=1280*y \/ 4*a<=15*1021*y)%Z
 | CrossThree=>(a<=1280*256*y \/ 4*a<=15*256*1021*y)%Z
 | CrossFour=>(a<=1280*256*1021*y \/ 4*a<=15*1021*256*1021*y)%Z
 | MergeTwo=>(28*1021*y<a)%Z
 | MergeFour=>False
 end.
End lin3f01_guard.

Module lin3h96_series.
Import lin3e221_loop lin3e137_cnt lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Lemma count_smallO o n : cntA (S n) o<=P0K (level n).
Proof.
 pose proof (lin3e477_index.last_margin (S n) o) as J. cbv zeta in J. replace (S n+3) with (level n) in J by (unfold level;lia).
 unfold pK,lin3e134_tok.expZ,lin3e477_index.last_index in J. destruct (Nat.even (S n));lia.
Qed.
(* the sizes that every reading behind a walk of u turns uses *)
Import lin3e20_zone lin3e93_sweep lin3e216_room lin3e223_place lin3e707_token lin3e707_train.
Lemma scales k u : 3<=k -> 4<=u<=P0K k ->
 (211<=P0K k /\ (64<=p4 (P0K k)<=p4 (PK k))%Z) /\ PK k=2*P0K k+2 /\ upperP k=4*PK k+8 /\ u*(PK k+3)<=P0K k*(2*P0K k+5) /\
 4*(PK k+3)<=u*(PK k+3) /\ 211*P0K k<=P0K k*P0K k /\ P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k /\
 lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256.
Proof.
 intros K (U4 & Ub). pose proof (lin3e707_token.large_scale k K) as Big. assert (PKe:PK k=2*P0K k+2) by reflexivity.
 split;[exact Big|]. split;[exact PKe|]. split;[unfold upperP,Pnx;lia|].
 split;[rewrite PKe;pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub) as H;clear - H;lia|].
 split;[apply Nat.mul_le_mono_r;exact U4|]. split;[apply Nat.mul_le_mono_r;exact (proj1 Big)|]. split;[clear;lia|].
 unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. clear;lia.
Qed.
(* what every reading from the open front uses *)
Lemma front_sizes o n u t :
 let m:=S n in let k:=level n in
 1<=u -> 2*t+2*u<=cntA m o+2 ->
 3<=k /\ PK k=2*P0K k+2 /\ lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256 /\
 (211<=P0K k /\ (64<=p4 (P0K k)<=p4 (PK k))%Z) /\ (p4 (PK k)<=p4 (upperP k))%Z /\ 211*P0K k<=P0K k*P0K k /\
 u<=P0K k /\ t<=P0K k /\ u*(PK k+3)<=2*(P0K k*P0K k)+5*P0K k.
Proof.
 intros m k U Sm. assert (K:3<=k) by (unfold k,level;lia). pose proof (large_scale k K) as Big.
 pose proof (count_smallO o n) as Cs. fold m k in Cs. assert (Ub:u<=P0K k) by lia.
 split;[exact K|]. split;[reflexivity|]. split;[unfold lin3e707_train.ceiling;rewrite Nat.pow_2_r;lia|].
 split;[exact Big|]. split;[apply compare_p4;unfold upperP,Pnx;lia|]. split;[apply Nat.mul_le_mono_r;lia|].
 split;[exact Ub|]. split;[lia|]. unfold PK. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia.
Qed.
End lin3h96_series.

Module lin3h96_walk.
Import Individual62 lin3e93_sweep lin3e714_reserve.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition deadR r Y (b:bool) q c :=
 if b then margin r Y KE 1 q c else margin r Y KV 1 q c.
End lin3h96_walk.

Module lin3e457_read.
Import lin3b2_rle lin3e9_inv lin3e20_zone lin3e26_step lin3e35_kap lin3e92_inv lin3e94_reg lin3e108_l1s lin3e452_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma read_full ka i t G R : 3<=ka -> expOK i (t+1) ->
 remaining_side ka i t G R=trailR (GsT ka i t G) (den R 0inf).
Proof.
 intros K E. unfold remaining_side,GsT,rzT.
 rewrite trailR_app,map_map. cbn [trailR]. f_equal. apply map_ext_in. intros j J. apply in_seq in J.
 cbv beta. unfold fB. pose proof (tok_div3 ka K i j ltac:(lia)
   ltac:(unfold expOK in *;lia)). unfold PK in *. lia.
Qed.
End lin3e457_read.

Module lin3i05_pinch.
Import lin3r_rules lin3e36_res lin3e137_cnt lin3e368_origin lin3e96_ind lin3e477_index lin3e705_end lin3e706_shape lin3e221_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma pair_index n h a :
 let m:=S n in let k:=level n in
 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false -> leftCount m=2 ->
 a+2*turnsLeft m h=nnL m-1 /\ 5<=nnL m /\ i0K k+(nnL m-3)+2=last_index m false.
Proof.
 intros m k A4 I N Two. destruct (turns_spec m h N) as (U1 & T).
 pose proof (stack_eq m) as Z. change (S m+2) with k in Z.
 unfold firstIndex,origin,last_index in *. cbv zeta in T. lia.
Qed.
End lin3i05_pinch.

Module lin3v21_three.
Import lin3e221_loop lin3r_rules lin3d28_dd lin3e36_res lin3e83_law lin3e35_kap lin3f01_tight lin3e705_end.
Local Open Scope nat_scope.
Definition leanGap ka i t (g:N) : N := Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12).
Definition leanHead n h t : Prop :=
 let m:=S n in let k:=level n in let v:=turnsLeft m h-1 in
 t<firstCount k (tailOffset m) (tailSeed m) v+2 /\ firstTag k (tailOffset m) (tailSeed m) v<>None.
Lemma end_obj (gl:N) z : lin3e51_sweepv.objsV [lin3e51_sweepv.OA [] gl] z=Dd *> [S0]^^(N.to_nat gl) *> z.
Proof. reflexivity. Qed.
End lin3v21_three.

Module lin3xt6_core.
(* Route-free.  The register's pass over a trail whose head is a lean unit (lin3v21_tight.seriesT), that unit's death end, and the frozen word behind it, for the registers of all routes at once.
   x = the head digit of lin3x04_series.phaseX. *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret
 lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard lin3f10_body lin3i03_meter lin3e331_unit lin3e105_skel.
Export lin3x04_series.
Import lin3e51_wakef lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
Lemma seriesT_words k G n t u os : seriesT k G n t u os -> exists p tt pre,os=pre++[OLean p (PK k-p-1) tt G []] /\ P0K k<=p<PK k /\ broad k
   (tt-2)%N /\ seriesL k n t u pre.
Proof.
 induction 1 as [m p tt M N Pp Bt|t u os m o H (p & tt & pre & -> & Pp & Bt & L) M N D].
 - exists p,tt,(@nil obL). split;[reflexivity|]. split;[exact Pp|]. split;[exact Bt|]. subst n. constructor. lia.
 - exists p,tt,(o::pre). split;[reflexivity|]. split;[exact Pp|]. split;[exact Bt|]. exact (extendL _ _ _ _ _ _ _ L M N D).
Qed.
Theorem series_walkX r k G n t u os x : x<=1 -> rOK r -> 3<=k -> seriesT k G n t u os ->
 forall f q s,(x=0 -> f=false) -> 64<=q -> q+u*(PK k+3)+n<=lin3e707_train.ceiling k+t -> phaseX r k x f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ phaseQ r (p4 (PK k)) x b w 2 d /\
  w+2+t=q+u*(PK k+3)+n /\
  (forall R,den (runsL k os R) 0inf=obj (Dd *> [S0]^^(N.to_nat G) *> den R 0inf)).
Proof.
 intros X01 R0 K H f q s Xf Q C F b. destruct (seriesT_words _ _ _ _ _ _ H) as (p & tt & pre & -> & Pp & Bt & L).
 destruct (words_walk x r k _ _ _ _ X01 R0 K L f q s Q ltac:(lia) (start_phase _ _ _ _ _ _ Xf F)) as (d & w & obj & len & St & A & W & I & Eq). fold b in A.
 pose proof (phase_bounds x b w X01) as (Wq & _).
 destruct (lean_read_r r k p tt (if b then KE else K1) (if b then x else 1-x) (startQ x b w) d
   R0 K ltac:(destruct b;discriminate) ltac:(lia) ltac:(lia) Pp Bt A) as (e & V & P).
 replace (startQ x b w+PK k+1) with (startQ x b (w+PK k+1)) in P by (unfold startQ;lia).
 exists e,(w+PK k+1). do 2 eexists. split;[exact (StepM_trans _ _ _ _ _ _ _ St (trainM_ok _ _ _ V))|].
 split;[exact P|]. split;[clear - I;lia|]. pose proof (proj1 (large_scale k K)) as U0.
 intro R. rewrite runsL_snoc,Eq. cbn [runsL trailRuns]. unfold leanRuns.
 rewrite trailRuns_den,trRuns_den,endRuns_den,lean_fast,markers,map_app,lin3d31_child.trainR_app,dts_train by lia. reflexivity.
Qed.
Theorem lean_close r k x f w0 t u n gl os d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesT k gl n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=64*p4 (upperP k))%Z -> lin3e105_skel.rN gl=3 ->
 phaseX r k x f w0 d0 ->
 let b:=lastSide f u in
 exists q obj len e,StepM d0 obj len e /\ q+t+x=w0+u*(PK k+3)+n+(if b then 2 else 1) /\
  66<=q /\ q+2*PK k+4<=lin3e707_train.ceiling k /\
  lin3e714_reserve.margin (r+1) (p4 (upperP k)) (if b then KV else KE) x q 3 e /\
  (forall R,den (runsL k os R) 0inf=obj (den R 0inf)).
Proof.
 intros X01 Xf R0 (R1 & Rc) K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) (Lr & Gl1) Gl2 D0 b.
 destruct (lin3h96_series.scales k u K (conj U4 Ub)) as ((Big & B1 & B2) & PKe & UPe & Mu & Mu4 & Sq & Mv & Cl).
 destruct (series_walkX r k gl n _ u _ x X01 R0 K Ser f w0 d0 Xf W0l ltac:(lia) D0) as (d1 & w1 & obj & len & Step & Ph & W0 & Eq).
 fold b in Ph.
 destruct (phase_bounds x b w1 X01) as (Start & End).
 pose proof (small_cost (P0K k) (startQ x b w1) ltac:(lia) ltac:(change (startQ x b w1<=lin3e707_train.ceiling k);lia)).
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 destruct (close_gap (r+1) (p4 (upperP k)) x b w1 d1 gl X01 R1 ltac:(lia) ltac:(lia) ltac:(lia)) as (d2 & E2 & Mf).
 { apply (lift_reserve r (p4 (PK k)));[exact (proj1 R0)|lia|lia|apply lin3xs6_rel.liftR_ok;lia|exact Ph]. }
 rewrite Gl2 in Mf.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step (fullM_motion _ [] _ _ E2)) as Run.
 exists (endQ x b w1). do 2 eexists. exists d2. split;[exact Run|].
 split;[unfold endQ;destruct b;lia|]. split;[lia|]. split;[lia|]. split;[exact Mf|].
 intros R. cbv beta. rewrite lin3v21_three.end_obj,<-(Eq R). reflexivity.
Qed.
(* over the folded word of the older train, behind a frozen word or a gap *)
Theorem older_dead r k x (b:bool) q s g :
 let p:=2*PK k+3 in x<=1 -> lin3f10_guard.rOK r -> 3<=k -> 66<=q -> q+p+1<=lin3e707_train.ceiling k -> bchk p g=true -> (p4 (P0K k)<=Z.of_N (g-bneed p)<=64*p4 (upperP k))%Z ->
 (if b then lin3e714_reserve.margin r (p4 (upperP k)) KE x q 3 else lin3e714_reserve.margin r (p4 (upperP k)) KV x q 3) s ->
 exists a,vitemV s (Bword (PK k) g)=Some a /\
  lin3e714_reserve.margin r (p4 (upperP k)) K1 (1-x) (q+p+(if b then 2+x else 1+x)) (lin3e105_skel.rN (g-bneed p)) a.
Proof.
 intros p X01 R0 K Q C Bc (Lo & Hi) D. destruct (large_scale k K) as (Big & B1 & B2). assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Bq:forall x,x<=q+p+1 -> (lin3e111_marg.BQ x<=p4 (P0K k))%Z) by (intros y Hy;apply small_cost;unfold lin3e707_train.ceiling in C;lia).
 pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(lia)) as Cp. pose proof (compare_p4 p (upperP k) ltac:(lia)) as Cu.
 set (y:=if b then q+x else q+x-1).
 pose proof (Bq q ltac:(lia)) as V0. pose proof (Bq (y+p) ltac:(unfold y;destruct b;lia)) as V1.
 assert (Lm:y+p<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r in C |- *. rewrite UPe,PKe. unfold y. destruct b;nia. }
 replace (q+p+(if b then 2+x else 1+x)) with (y+p+2) by (unfold y;destruct b;lia).
 apply (lin3f14_frozen.frozen_E r (upperP k) (PK k) b x q 3 s g r (p4 (upperP k)));fold p y;
   [exact X01|exact R0|lia|lia|lia|exact Lm|lia|lia|exact Bc|left;auto|lia|destruct b;auto].
Qed.
(* The lean unit's dead end (the closing gap reduced to gl) and the frozen word: on whatever side the register arrives, it leaves in K1 with head digit
   1-x and the residue of the word. The exit size does not depend on x or on the side. *)
Theorem lean_word r k x f w0 t u n gl os cr d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesT k gl n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=64*p4 (upperP k))%Z -> lin3e105_skel.rN gl=3 ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepM d0 obj len e /\ q+t=w0+u*(PK k+3)+n+p+3 /\
  lin3e714_reserve.margin (r+1) (p4 (upperP k)) K1 (1-x) q (lin3e105_skel.rN (cr-bneed p)) e /\
  (forall R Rr,den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) -> den (runsL k os R) 0inf=obj (den Rr 0inf)).
Proof.
 intros p X01 Xf R0 R1 K Ser U N T8 W0 G Gl2 Bc (Clo & Chi) D0.
 destruct (lean_close r k x f w0 t u n gl os d0 X01 Xf R0 R1 K Ser U N T8 W0 G Gl2 D0)
   as (q & obj & len & d & Step & Q & Q66 & C & M & Eq).
 set (b:=lastSide f u) in *.
 pose proof (compare_p4 (P0K k) (upperP k) ltac:(unfold upperP,Pnx,PK;lia)) as Up.
 destruct (older_dead (r+1) k x (negb b) q d cr X01 (proj1 R1) K Q66 ltac:(fold p;unfold p;lia) Bc
   ltac:(fold p;lia) ltac:(destruct b;exact M)) as (e & E & Mf).
 fold p in Mf. eexists. do 2 eexists. exists e.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Step (vitemVM_ok _ _ _ E))|]. split;[|split;[exact Mf|]].
 - destruct b;cbn [negb] in *;lia.
 - intros R Rr HR. cbv beta. rewrite <-HR,<-Eq. reflexivity.
Qed.
End lin3xt6_core.

Module lin3i03_front.
Import lin3r_rules lin3b2_rle lin3e93_sweep lin3e223_place lin3h96_walk lin3i03_meter.
Local Open Scope nat_scope.
Definition passedM (M:Z) m (b:bool) (q c:nat) (Rr:list run) (dst:Q*tape) : Prop :=
 metAt M m (fun e=>deadR 9 (p4 (upperP (S m+2))) b q c e) (den Rr) dst.
End lin3i03_front.

Module lin3v21_fser.
Import lin3e36_res lin3e83_law.
Local Open Scope nat_scope.
Definition leanGap ka i t (g:N) : N := Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12).
End lin3v21_fser.

Module lin3f20_seed.
Import Individual62 lin3e9_unit lin3e38_sz lin3e38_lvl lin3e41_tow lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order
 lin3e664_prefix lin3e669_origin lin3e714_train lin3e259_index lin3e717_cap lin3e717_gap lin3e717_paid lin3e715_saved lin3e696_last lin3e669_align
 lin3e653_find lin3e695_law lin3e671_law lin3e717_digits lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt.
Lemma full_end k y :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let j:=markerAt 2 C in
 let P:=upperP k in let x:=valueAt d r C j in
 6<=k -> ~rootFirst k C -> rootFull k C -> y<=limit P ->
 endBounds P y (Z.to_N (x-tollL P)).
Proof.
 intros C d r j P x K NF Y U.
 destruct (full_last k C (lin3r_rules.le_4_6 _ K) Y) as [X|[_ E]];[contradiction|]. fold j in E.
 unfold rootFull in Y. fold C d r j x P in Y. change (tollL P<=x)%Z in Y.
 pose proof (proj1 (bottom_ready k (lin3r_rules.le_4_6 _ K))) as V. change (viable d r) in V.
 pose proof (proj1 (room_digits k C ((C+1)/2) K (le_n _) (le_n _))) as Age.
 unfold clearanceExp in Age.
 assert (Ej:j=(C+1)/2) by (unfold j,markerAt;lia).
 assert (J1:1<=(C+1)/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (root_clearance k C j y K (le_n _) ltac:(lia) U) as D.
 fold C d r x P in D. pose proof (BQ_ge y).
 apply end_form.
 - destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) as (_ & _ & S3).
   change (boundary_at (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) with (rootLen k C) in S3.
   rewrite E in S3. pose proof (proj1 (Z.leb_le _ _) (S3 (j-1) ltac:(lia))) as Bd.
   pose proof (floor_root k (C-1) (j-1) (lin3r_rules.le_4_6 _ K) ltac:(lia)) as Fl. fold d r in Fl.
   pose proof (mark_across d r C (j-1) (proj1 V) ltac:(lia)) as Ma.
   replace (S (j-1)) with j in Ma by lia. fold x in Ma.
   change (valueAt d r C (j-1)<=AP P)%Z in Bd.
   pose proof (regPL k 1 ltac:(lia)) as L. change (RegSz P) in L.
   rewrite (AP_R _ L) in Bd. pose proof (L_A P L). unfold tollL.
   rewrite (UK_R P L),p4_eq. split;[unfold tollL in D,Y;rewrite (UK_R P L) in D,Y;lia|lia].
 - pose proof (marker_digit k C j (lin3r_rules.le_4_6 _ K) ltac:(lia)) as Dg. fold d r x in Dg.
   pose proof (toll_digit k (lin3r_rules.le_4_6 _ K)) as F. fold P in F. lia.
Qed.
End lin3f20_seed.

Module lin3w59_price.
Import lin3e223_place lin3e105_skel lin3e223_cycle lin3e223_token lin3e224_rear lin3e703_open lin3e51_wakef lin3f15_child lin3e35_kap lin3f16_price.
Local Open Scope Z_scope.
Theorem rear_price_base k i t s mm :
 (3<=k)%nat -> gates k i t -> carryData k i t s mm -> baseGates k (i+8) (S (S t)) ->
 let j:=(i+8)%nat in let d:=S (S t) in
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof. intros K G CD BG. exact (lin3f16_price.rear_price_at k i t (i+8) (S (S t)) s mm K G CD BG). Qed.
End lin3w59_price.

Module lin3xw2_fold.
(* The two contacts on the first blank. KE starts at residue zero.
   K1 can wake at either even residue. *)
Import Individual62 lin3t_round lin3e82_tok lin3e88_dec lin3e90_dig lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry lin3c3_marker lin3d25_train
 lin3e0_fastphi lin3e17_val lin3e51_wake lin3e107_cfold lin3e93_sweep lin3v07_zero lin3w58_desc lin3f79_pot lin3xt6_core lin3xs8_lad lin3xs8_ladcell
 lin3xw2_touch lin3xw2_tail lin3e107_frzv lin3e126_foldz.
Local Open Scope nat_scope.
Definition vfst (s : sst) (room : N) :=
  let '(_,_,_,Iv) := s in
  if Nat.eqb (bres Iv) 0 then contactE s room else None.

Theorem vfst_first s X0 obj beh Mo Mb s1 : (forall r, obj r = Mo *> r) -> (forall r, beh r = Mb *> r) ->
  (forall D K l n r, sweepE [3] (enc D) = End (stkL K) ->
    cfgR l n (enc (2 :: D)) (tc tE *> obj r) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^(N.to_nat X0) *> beh r)) ->
  length Mo <= length Mb + 16 * N.to_nat X0 + 1000 -> vfst s X0 = Some s1 -> lin3f79_base.First s obj (length Mo) beh (length Mb) s1.
Proof.
  intros EO EB T B E. destruct s as [[[k Hd] q] Iv]. unfold vfst in E.
  destruct (Nat.eqb (bres Iv) 0) eqn:C; [|discriminate]. destruct k; try discriminate.
  refine (lin3xu4_word.contact_first Hd q Iv X0 obj beh Mo Mb s1 EO EB _ B E).
  apply Nat.eqb_eq in C. rewrite C. exact (touch_0 obj beh _ T).
Qed.
Theorem wakeK_first s X0 Y Far Beh obj Mo Mb s1 : (forall r, obj r = Mo *> r) -> (forall r, Beh r = Mb *> r) -> (forall r, obj r = fzV Y (Far r)) ->
  (forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
    cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (Far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(N.to_nat X0 - 3) *> Beh r)) ->
  length Mo <= length Mb + 16 * N.to_nat X0 + 1000 -> wakeK s X0 = Some s1 -> lin3f79_base.First s obj (length Mo) Beh (length Mb) s1.
Proof.
 intros EO EB EZ WT Bd HV W G HR. split.
 { destruct s as [[[k Hd] q] Iv]. unfold wakeK in HV. destruct k; try discriminate HV.
   destruct (Nat.even (bres Iv)) eqn:CE; [|discriminate]. exact (wake_even Hd q Iv X0 Y Far Beh obj Mo Mb s1 EO EB EZ WT CE HV W G HR). }
 { refine (wake_cost _ _ _ _ _ _ _ HV HR _). lia. }
Qed.

(* i counts the markers between the first contact and refreezing.
   For i=0 the first blank was already the gap X. *)
Definition rung_marks w i (X:N) : list N :=
  match i with O => [] | S j => hsL w j ++ [X] end.

Lemma rung_behind w P e i g Y r :
  Z.to_nat (gapYn w P (N.to_nat e)) = N.to_nat Y ->
  lnxt w P (N.to_nat e) (N.to_nat g) i r =
  tailO (rung_marks w i (3*e+20)) w Y P g r.
Proof.
  intro E. destruct i as [|j]; cbn [lnxt rung_marks]; unfold tailO.
  - unfold lend. cbn [List.map trainR]. rewrite E. reflexivity.
  - rewrite lbeh_train, List.map_app, lin3d31_child.trainR_app.
    cbn [List.map trainR]. unfold tbeh. rewrite E.
    replace (N.to_nat (3*e+20)) with (3*N.to_nat e+20) by lia. reflexivity.
Qed.
Lemma trainR_L6 hs : forall r, trainR (List.map N.to_nat hs) r = List.flat_map (fun h => mk6 ++ [S0]^^(N.to_nat h)) hs *> r.
Proof. induction hs as [|h t IH]; intro r; [reflexivity|]. cbn [List.map trainR List.flat_map]. rewrite IH, !Str_app_assoc. reflexivity. Qed.
Lemma flat6_len hs : length (List.flat_map (fun h => mk6 ++ [S0]^^(N.to_nat h)) hs) = tlenN hs.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [List.flat_map tlenN]. rewrite !length_app, lpow_length, IH. change (length mk6) with 6. cbn [length]. lia. Qed.
Lemma tailO_list ms w Y P g : exists M, (forall r, tailO ms w Y P g r = M *> r) /\ length M = tailC ms w Y P g.
Proof.
  exists (List.flat_map (fun h => mk6 ++ [S0]^^(N.to_nat h)) ms ++ fzBL w (N.to_nat Y) ++ fbL P (N.to_nat g)). split.
  - intro r. unfold tailO. rewrite trainR_L6, fbehind_L, fzB_L, !Str_app_assoc. reflexivity.
  - unfold tailC. rewrite !length_app, flat6_len. lia.
Qed.
End lin3xw2_fold.

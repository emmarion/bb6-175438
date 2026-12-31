(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e74_to_e96_ind e235_to_x75_room e306_to_e534_residue d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e112_to_e216_room
 e115_to_e211_gate e121_to_e202_path e136_to_e608_balance e137_to_e293_walk e17_to_e54_endl e197_to_e356_size e201_to_e203_parent e206_to_e618_low
 e209_to_zq_tail e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e22_to_e57_ev e242_to_f44_endv
 e311_to_e525_entry e360_to_e496_extra e37_to_e127_toti e38_to_e239_charge lin3i26_late e478_to_e478_gen e52_to_e52_e2 e83_to_e105_model
 e89_to_e701_range e107_to_e472_return e111_conv_to_int e126_to_e402_gate e134_to_i06_rear e50_to_e54_e3end r_to_t_count.
From L3 Require lin3b1_jump lin3e212_merge lin3e221_loop lin3e35_kap lin3e93_sweep lin3e9_inv lin3r_round lin3r_rules.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h04_return.
Import lin3e216_room lin3e123_tg lin3d25_train lin3e111_marg lin3e714_reserve lin3e714_read lin3r_rules lin3r_round lin3b1_jump lin3e126_read
 lin3e213_train lin3e213_contact lin3e93_sweep lin3e366_drop lin3t_round lin3e136_fs lin3e136_frz lin3e9_inv lin3m2_ahalf lin3e212_merge
 lin3e218_space lin3e218_return.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* A register in the lower half of its range reads two trains that end in Wide. The first end gives it a head digit zero,
   the second one takes it away again, and without a head it returns in the gap. *)
Theorem return_pair r q p t b s B g l X h R c : let z:=t+S (p+q) in
 1<=r<=5 -> 5<=t -> 1<=p<=S t -> (BQ q<=2*p4 p-2)%Z -> (BQ (p+q)<=Z.of_nat g<=64*p4 t)%Z -> (BQ z<=2*p4 t-2)%Z ->
 margin (Z.of_nat r) (p4 t) KE 0 q b s -> lower s -> slack z h ->
 holding s B (ls l (btoks [X])) (train Wide p g (train Wide t h R)) c ->
 exists u G, (3*p4 z<=Z.of_nat u<=Z.of_nat (massO p B g+trainMass t)+33*p4 z /\ Z.of_nat h-40*p4 z<=Z.of_nat G<=Z.of_nat h)%Z /\
 c -[tm]->+ walkS l [X] (N.of_nat (5+u)) (frozen0 z G R).
Proof.
 rewrite (Nat.add_comm p q). intros z Rr T5 Pp Fee1 Gg Fee2 M L A H. unfold slack in A.
 pose proof (compare_p4 5 t T5) as Big. change (p4 5) with 1024%Z in Big. pose proof (compare_p4 (S t) z ltac:(lia)) as Tz. rewrite fourS in Tz.
 destruct (train_step (Z.of_nat r) t KE 0 q b s p Wide g _ _ _ _ ltac:(clear - Rr;lia) ltac:(clear - Big;lia) ltac:(discriminate) ltac:(clear - Pp;lia) Fee1 M Gg eq_refl) as (s1 & T1 & M1 & L1).
 destruct (pass_word _ _ _ _ _ _ (train Wide t h R) _ T1 H) as (c1 & R1 & H1).
 assert (E:z=S (q+p)+t) by (unfold z;clear;lia). set (w:=S (S z)). pose proof (BQ_ge z) as Bz.
 assert (Pw:p4 w=(16*p4 z)%Z) by (unfold w;rewrite !fourS;clear;lia).
 destruct (train_return (Z.of_nat r) t KE 1 (S (q+p)) _ s1 t Wide KE w _ l (btoks [X]) h R c1 ltac:(clear - Rr;lia) ltac:(clear - Big;lia) ltac:(discriminate) ltac:(clear - T5;lia)
   ltac:(clear - Fee2 E;rewrite E in Fee2;unfold BQ,passesZ in *;lia) ltac:(rewrite <-E;clear - Fee2 Big;lia) M1 (L1 L) ltac:(intro;rewrite <-E;reflexivity)
   ltac:(rewrite <-E,Pw;clear - Fee2 A Tz Big;lia) H1) as (V & y & G & (Low & Up & _) & End & Gap & Count).
 rewrite <-E in Up. rewrite Pw in Low,Up. pose proof (cwx_ub w) as Cw.
 cbn [endNeed endGap freeze_count isV kT tlen tc length] in Gap,Count. change (length (cells Wide)) with 10 in Count.
 assert (F:(16*p4 z<=5*V)%Z) by (clear - Low Rr Tz Big;nia).
 assert (Yb:(3*p4 z+3<=Z.of_nat y<=Z.of_nat (massO p B g+trainMass t)+33*p4 z)%Z) by (unfold massO;clear - Count F Up Fee2 Tz Big Bz;unfold w in *;lia).
 exists (y-3),G. split;[split;[clear - Yb;lia|clear - Gap Up Cw Fee2 Tz Big Bz F;unfold w in *;lia]|].
 eapply evstep_progress_trans;[exact R1|]. rewrite (walkS_chr _ _ _ _ y) by (clear - Yb Tz Big;lia). cbn [endCfg freeze_tape isV kT tc] in End.
 rewrite <-lin3e58_eb.wov_fzB in End by (unfold w;clear;lia). replace (S (w-1)) with w in End by (unfold w;clear;lia).
 unfold frozen0,WOv. fold w. rewrite Str_app_assoc,<-lin3b1_jump.rs_flat. exact End.
Qed.
End lin3h04_return.

Module lin3i26_open.
Import lin3h04_return lin3e226_train lin3e38_sz lin3r_rules lin3e17_any lin3e216_room lin3e213_contact lin3e36_res lin3e209_supply lin3e213_pair
 lin3e203_parent lin3e201_apply lin3e216_five lin3e218_space lin3e218_return lin3e360_gap lin3e221_loop lin3e92_inv lin3e225_path lin3e226_space
 lin3e20_zone lin3e35_kap lin3e9_inv lin3e93_sweep lin3r_round lin3d25_train lin3e51_wake lin3h03_start lin3e483_join lin3e494_front lin3e221_cross
 lin3e225_short lin3e221_blocks lin3e223_place lin3d28_dd lin3e451_pairs lin3e96_ind.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* At the irregular opening the first placement has two more rear
   trains. Read the merged register directly and return across both. *)
Theorem opening_pair n b y h l r :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in
 3<=ka -> (4^Z.of_nat (PK ka)<=Z.of_nat b)%Z -> (Z.of_nat b<=3*p4 (S (countT ka)))%Z ->
 (p4 (countT ka)<=Z.of_nat y<=64*p4 (sizeV (t0 n)))%Z -> slack z h ->
 exists u G, (3*p4 z<=Z.of_nat u<=110*p4 z /\ Z.of_nat h-40*p4 z<=Z.of_nat G<=Z.of_nat h)%Z /\
 placed ka 5 0 (residual ka 7 2 l) b (train Wide (countT ka) y (train Wide (sizeV (t0 n)) h r)) -[tm]->+
 returned ka 7 0 l u (frozen0 z G r).
Proof.
 intros ka z K B Top Y Sl. assert (H:3<=ka) by lia.
 set (p:=countT ka) in *. set (q:=sizeM ka) in *.
 assert (Sizes:10<=p /\ p+3<=q<=3*p).
 { pose proof (PZ ka H). pose proof (lZ ka H). unfold p,q,countT,tsize,sizeM,PEof,PK. lia. }
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as Sep. rewrite !fourS in Sep. rewrite fourS in Top.
 pose proof (four_pos p).
 pose proof (early_merge ka 7 0 K ltac:(lia) ltac:(lia)) as Test.
 pose proof (proj2 Test) as Band. change (2+0) with 2 in Band.
 unfold lin3e115_entry.bandR in Band. apply Z.leb_le in Band.
 pose proof (rem_nonneg ka 7 2 H ltac:(unfold expOK;lia)) as Lo.
 assert (Hi:(4*remT ka 7 2<=4^Z.of_nat (PK ka))%Z) by lia.
 pose proof (lin3e220_merge.contact_range (PK ka) _ b (lin3e104_cst.szPL ka 0 H) Lo Hi ltac:(pose proof (lin3e38_sz.A_big _ (regP ka H));lia) ltac:(unfold q,sizeM in *;lia)) as Bounds.
 set (d:=lin3e220_choice.signedM ka 7 2 b).
 change ((p4 q<=2*d /\ 2*d<3*p4 q)%Z) in Bounds.
 assert (Low:(value q d<=2*p4 q)%Z) by (pose proof (base_range q);unfold value;lia).
 set (R:=train Wide p y (train Wide (sizeV (t0 n)) h r)).
 destruct (lin3e368_carry.merge_placed ka 5 0 b l R K (lin3e221_cross.merge_full _ _ _ Test) B)
   as (rho & m & c & (I & Fit & D & O) & Run).
 set (X:=Z.to_N (lin3e83_law.tok1 ka 7)).
 pose proof (lin3e220_merge.paid_register (PK ka) (remT ka 7 2) rho m c b (ls l (btoks [X])) R
   ltac:(lia) I D O) as Reg.
 set (M:=lin3e220_merge.mergedMass (PK ka) (remT ka 7 2) b).
 assert (Older:S (p+q)=2*sizeV (t0 n)+4) by exact (proj1 (lin3e217_train.older_sizes n)).
 assert (T0:10<=sizeV (t0 n)) by (pose proof (proj1 (lin3e201_apply.sizes n));unfold sizeV;lia).
 set (t:=sizeV (t0 n)) in *. assert (T4:t+4<=q) by (destruct (lin3e201_apply.sizes n) as (T20 & Wd & _);unfold lin3e197_dash.wide in Wd;unfold t,q,sizeV,sizeM,PEof,PK,ka;lia).
 assert (Sp:(11000*(Z.of_nat p+1)<=p4 p)%Z) by (pose proof (lin3e214_end.scale_square p (proj1 Sizes)) as Sq;clear - Sq Sizes;nia).
 assert (F1:(lin3e111_marg.BQ q<=2*p4 p-2)%Z) by (unfold lin3e111_marg.BQ,lin3e93_sweep.passesZ;clear - Sp Sizes;lia).
 assert (F2:(lin3e111_marg.BQ (p+q)<=Z.of_nat y<=64*p4 t)%Z) by (split;[unfold lin3e111_marg.BQ,lin3e93_sweep.passesZ;clear - Sp Sizes Y;lia|exact (proj2 Y)]).
 pose proof (lin3e366_ends.short_fee t (2*t+4) T0 ltac:(clear;lia)) as F3. replace (2*t+4+t) with (t+S (p+q)) in F3 by (clear - Older;lia).
 destruct (return_pair 5 q p t _ _ M y l X h r _ ltac:(clear;lia) ltac:(clear - T0;lia) ltac:(clear - Older T4 Sizes;lia) F1 F2 F3
   (lin3e366_ends.loose_margin q t d ltac:(clear - T0;lia) T4 Bounds) Low Sl Reg) as (u & G & ((U & V) & Gap) & Finish).
 exists u,G. split;[split;[split;[exact U|]|exact Gap]|].
 - pose proof (lin3e220_merge.merged_bound (PK ka) _ b (regP ka H) Lo Hi ltac:(unfold q,sizeM in *;lia)) as C.
   change (Z.of_nat M<=256*p4 q)%Z in C.
   pose proof (compare_p4 (S q) z ltac:(unfold q,z,lin3e218_return.depth,height,ka;lia)) as A. rewrite fourS in A.
   pose proof (compare_p4 (S (S (S t))) z ltac:(change z with (t+S (p+q));clear - Sizes;lia)) as Tz. rewrite !fourS in Tz.
   pose proof (lin3e225_return.return_limit z M p t y) as Mass.
   fold ka p z in V. change (t+S (p+q)) with z in U,V. unfold z,p,lin3e218_return.depth,height,ka in *. lia.
 - exact (progress_trans _ _ _ _ Run Finish).
Qed.
(* The front descent costs at most 24·4^t, where t is its size.
   The return costs at most 40·4^z, where z is the larger depth. *)
Theorem prepare n g r src :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in
 5<=ka -> lin3e218_space.ample z g -> irr_started n g r src ->
 exists m G, (3*p4 z<=Z.of_nat m<=110*p4 z /\ Z.of_nat g-64*p4 z<=Z.of_nat G<=Z.of_nat g)%Z /\
 src -[tm]->+ lin3e494_front.returned ka 7 0 (leftFrom ka 9 (Lres (S n))) m (frozen0 z G r).
Proof.
 intros ka z K5 Room (Y & Hh & v & Hg & (Y0 & Y1) & (Lo & Hi) & Run).
 fold ka in Y0,Y1,Lo,Hi,Run.
 pose proof (compare_p4 (sizeV (t0 n)) z (Nat.le_add_r _ _)) as Cost.
 assert (Sl:lin3e218_space.slack z Hh).
 { unfold lin3e218_space.ample in Room. unfold lin3e218_space.slack. lia. }
 assert (Fund:(64*p4 (baseE ka)<=Z.of_nat v)%Z).
 { pose proof (compare_p4 (S (S (S (baseE ka)))) (S (countT ka))
     ltac:(unfold baseE,countT,tsize;lia)) as T.
   rewrite !fourS in T. rewrite fourS in Lo. lia. }
 destruct (first_placement (S n) 5 v ltac:(fold ka;lia) Fund)
   as (b & _ & Ceil & (Lb & _) & Path).
 pose proof (compare_p4 7 (baseE ka) ltac:(pose proof (PZ ka ltac:(lia));unfold baseE;lia)) as Large. change (p4 7) with 16384%Z in Large.
 fold ka in Lb.
 destruct (opening_pair n b Y Hh (leftFrom ka 9 (Lres (S n))) r ltac:(fold ka;lia) ltac:(fold ka;rewrite <-p4_eq;replace (baseE ka) with (S (PK ka)) in Lb by (unfold baseE,PK;lia);rewrite fourS in Lb;lia) ltac:(fold ka;lia)
   (conj Y0 Y1) Sl) as (m & G & (U & Cap) & Cont).
 exists m,G. split;[fold z in U,Cap;lia|].
 eapply progress_trans;[exact Run|]. eapply progress_trans;[apply Path|].
 rewrite (left_pair ka (5+2)) by (lia || (apply lin3e78_old.early_fits;lia)). exact Cont.
Qed.
(* The register of the root meets the frozen word like that of a loose row. *)
Theorem opened n g res r src :
 let ka:=level n in let e:=exitSize n in
 5<=ka -> lin3e25_body.Fin r -> irr_started n g r src -> e+3<=res -> lin3e218_space.ample res g ->
 exists c, src -[tm]->+ c /\ lin3h13_start.registerAt true n e res g (lin3h09_side.wordRear r) c.
Proof.
 intros ka e K5 Rf Start Le Big. set (z:=lin3e218_return.depth n).
 pose proof (far_scales n) as Far. pose proof (deep_upper n) as Deep. fold ka z in Far,Deep.
 assert (Ee:e=lin3e521_scale.dbHeight (upperP ka) (S (S z))) by (unfold e,exitSize,trainExit,childP,lin3e521_scale.dbHeight,lin3e371_end.endHeight;rewrite <-high_eq;fold ka z;lia).
 assert (Space:lin3e521_scale.spacing (upperP ka) (S (S z))).
 { pose proof (proj1 (proj2 (exit_scale n))) as Sc. fold ka z in Sc. unfold lin3e521_scale.spacing. rewrite <-high_eq. clear - Far Deep Sc. unfold upperP,Pnx in Deep. lia. }
 pose proof (compare_p4 z res ltac:(rewrite Ee in Le;unfold lin3e521_scale.dbHeight,lin3e371_end.endHeight in Le;lia)) as Re. pose proof (four_pos z).
 unfold lin3e218_space.ample in Big.
 destruct (prepare n g r src K5 ltac:(unfold lin3e218_space.ample;fold z;lia) Start)
   as (m & G & ((M & Mup) & Gap) & Run).
 fold z in M,Mup,Gap,Run. change (S (S n)+2) with ka in Run.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (lin3e216_room.compare_p4 2 z ltac:(unfold upperP,Pnx in Deep;lia)) as Few. change (p4 2) with 16%Z in Few.
 destruct (lin3i26_late.late_opening true n (N.of_nat (5+m)) z (S (S z)) res g G (lin3h09_side.wordRear r) K5 Deep ltac:(fold ka;lia)
   ltac:(rewrite nat_N_Z;lia)
   (lin3h13_words.word_contacts r Rf) Space
   ltac:(fold ka;rewrite <-Ee;exact Le) (lin3h09_side.fin_word r false _ _ Rf) ltac:(lia)
   ltac:(unfold lin3e532_budget.creditAt,lin3e203_ret.power;pose proof (Z.pow_nonneg 4 (Z.of_nat (S (S z)+3)) ltac:(lia));lia)) as (dst & Late & Reg).
 fold ka in Reg. rewrite <-Ee in Reg. exists dst. split;[|exact Reg].
 refine (progress_trans _ _ _ _ Run _). rewrite lin3e227_place.returned_ready. exact Late.
Qed.
End lin3i26_open.

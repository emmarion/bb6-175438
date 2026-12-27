(* 49 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e106_to_e194_cut e115_to_e362_gate
 e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e206_to_e742_upper e208_to_e371_end
 e210_to_e221_start e213_to_e220_choice e222_to_e364_carry e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e233_mark
 e229_to_e549_four e22_to_e55_even e232_to_e493_land e261_to_e355_merge e267_to_e581_range e269_to_e581_low e26_to_e485_digits e270_to_e593_tail
 e272_to_e501_sheet e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e354_to_e490_anchor e36_to_e78_old e38_to_e579_speed
 e38_to_e772_index e39_to_e365_tight e39_to_e523_paid e39_to_w08_pow e40_to_e108_tow e48_to_e88_norm e503_to_e538_tests e51_to_e111_item
 e51_to_e93_frz e74_to_e196_spill e74_to_e84_seq e82_to_e90_run e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e239_cells.
Import lin3t_round lin3k_phi lin3b1_jump lin3e9_inv lin3e16_child lin3e17_val lin3e38_lvk lin3e216_room lin3d14_kappa lin3d31_orbit lin3e200_size
 lin3e136_gap lin3e107_cfold lin3e35_cst lin3e212_upper lin3e233_word lin3e233_pass lin3e233_mark lin3e93_sweep.
Local Open Scope Z_scope.
Lemma even_cells p rho : cE p rho<=9*Z.of_nat p+8.
Proof.
 unfold cE. rewrite <-phiE_N,rl_enc,len_phiE. unfold phiE. cbn [dsum].
 rewrite lin3d14_kappa.dsum_app. cbn [dsum].
 pose proof (lin3d14_kappa.dsum_dg_le (blk p (N.to_nat rho))) as B.
 rewrite blk_len in B. lia.
Qed.
Lemma odd_cells q s : Z.of_nat (cellsFN (FO q t1) s)=cO q s+1.
Proof. rewrite cellsO. unfold cO. rewrite <-phiO_N. lia. Qed.
Lemma object_bound q p I X z b :
 scales3 q p -> Rep (firstOdd q I) X (N.of_nat z) ->
 Z.of_nat (clS (firstOdd q I) X+olen1 (lastObj p b))<=Z.of_nat b+64*p4 q.
Proof.
 intros (A & J) (_ & L & _).
 pose proof (train_cost (dtsN (S (S p)))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (S (S p))) as C. rewrite <-p4_eq in C.
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (p4_lin q ltac:(lia)) as M. rewrite <-p4_eq in M.
 unfold firstOdd,lastObj. cbn [clS olen1]. rewrite Nat2N.id.
 rewrite cl_P by (discriminate || reflexivity). cbn [lin3e82_word.hc tlen kT tc length].
 pose proof (lin3e35_cst.cellsW_le X). lia.
Qed.
End lin3e239_cells.

Module lin3e255_base.
Import lin3e20_zone lin3e41_tow lin3e228_free lin3e227_relay lin3e223_place lin3e221_loop.
Local Open Scope nat_scope.
Definition TowerAt n N k i t l Rt ds ss c :=
 let ka:=level n in
 TInv ds ss /\
 (match ss with []=>False | s::_=>Aligned ka i t s end) /\
 Relay n N k i t l (denZ (upperP ka) (zoneT ds ss []) Rt) c.
End lin3e255_base.

Module lin3e261_extend.
Import lin3e41_tow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma old_classes ds e : TowD (ds++[e]) -> TowD ds.
Proof.
 induction ds as [|d ds IH];[intro;exact I|].
 intros (D & C & U). split;[exact D|]. split;[destruct ds;[exact I|exact C]|exact (IH U)].
Qed.
Lemma spare_class ds ss e :
 length ds=length ss -> TInv ds ss ->
 TInv (ds++[e]) ss /\ zoneT (ds++[e]) ss []=zoneT ds ss [].
Proof.
 revert ss. induction ds as [|d ds IH];intros [|s t] L H;try discriminate.
 - split;[exact I|reflexivity].
 - injection L as L. destruct H as (D & C & U).
   destruct (IH t L U) as [M Z0]. split.
   + split;[exact D|]. split;[|exact M].
     destruct ds as [|f ds];[destruct t;[exact I|discriminate]|exact C].
   + cbn [app zoneT]. rewrite Z0. reflexivity.
Qed.
End lin3e261_extend.

Module lin3e263_live.
Import lin3e41_tow lin3e255_tick lin3e263_age lin3e263_scheme lin3e263_rule lin3e261_extend lin3e255_base lin3e259_block lin3e221_loop lin3e38_k2.
Local Open Scope nat_scope.
Definition LiveInv n N l Rt ds A h skip Q top c :=
 let mode:=established A h skip in
 let ss:=buildAt ds mode Q (currentR (level n) A Q) top in
 timed ds ss mode Q top /\
 TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c.
Local Opaque buildAt timed TInv lin3e228_free.Aligned lin3e227_relay.balanceAt.
Lemma enter_live n N l Rt a b w tail ss A h skip Q top c :
 let ka:=level n in let ds:=root ka a b w::tail in
 TowD ds -> timed ds ss (established A h skip) Q top ->
 TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c ->
 LiveInv n N l Rt ds A h skip Q top c.
Proof.
 intros ka ds D X U. destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 unfold LiveInv. fold ka.
 pose proof (build_correct (root ka a b w) tail s t (established A h skip) Q (currentR ka A Q)
    top D (hres2_K ka ltac:(unfold ka,level;lia)) (proj1 U) (proj2 (proj1 (proj2 U))) X) as E.
 fold ds in E. rewrite E. exact (conj X U).
Qed.
Lemma extra_tower n N k i t l Rt ds ss e mode Q top c :
 let larger:=ds++extra ds e mode Q in
 TowD larger -> timed ds ss mode Q top ->
 TowerAt n N k i t l Rt ds ss c ->
 TowD ds /\ TowerAt n N k i t l Rt larger ss c.
Proof.
 cbv zeta. destruct (extra_cases ds e mode Q) as [E|E];rewrite E.
 - rewrite app_nil_r. intros D _ T. exact (conj D T).
 - intros D X (T & F & R).
   destruct (spare_class _ _ e (timed_length _ _ _ _ _ X) T) as [T' W].
   split;[exact (old_classes _ _ D)|].
   split;[exact T'|]. split;[exact F|]. rewrite W. exact R.
Qed.
End lin3e263_live.

Module lin3e263_tick.
Import lin3e257_budget lin3e258_forecast lin3e263_scheme lin3e263_rule.
Local Open Scope nat_scope.
Lemma full_form mode Q s :
 dated mode Q (brief s) -> fullAt Q=true ->
 exists rs G g gf, s=(rs,G,Some g,Some gf).
Proof.
 intros (_ & E & _) H. unfold fullAt in H. apply Nat.eqb_eq in H.
 rewrite brief_phase,H in E.
 destruct s as [[[rs G] [g|]] [gf|]];try discriminate.
 do 4 eexists;reflexivity.
Qed.
Local Opaque betweenD lin3e259_origin.recover forecast lin3e255_tick.tick localOK lin3e261_pay.birthOK lin3e259_index.clockAt lin3e263_age.countAt
 lin3e263_age.upperTime fullAt.
End lin3e263_tick.

Module lin3e268_horizon.
Import lin3e38_lvl lin3e259_block lin3e264_height lin3e264_layout lin3e267_class lin3e39_ncfz lin3e40_w3 lin3e268_profile lin3e137_cnt lin3e35_kap.
Local Open Scope nat_scope.
Local Opaque kL PL.
Lemma total_chunks m irr :
 cntA m irr < 8 * 4^(m+2).
Proof.
 pose proof (kL_closed m) as E.
 assert (P:(0<(4:Z)^Z.of_nat (m+2))%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (B:Z.of_nat (4^(m+2))=(4^Z.of_nat (m+2))%Z) by (rewrite Nat2Z.inj_pow;reflexivity).
 unfold cntA. destruct (Nat.even m),irr;lia.
Qed.
Theorem frame_height m irr A b Q :
 2*pairsAt A Q<=cntA m irr -> extraCount b Q<=m.
Proof.
 intro H. pose proof (total_chunks m irr) as E.
 assert (B:Q-16*b<4^(m+2)) by (unfold pairsAt in H;lia).
 unfold extraCount. destruct (height_band (Q-16*b)) as (_ & _ & [J|L]);[lia|].
 destruct (le_dec (height (Q-16*b)-2) m);[assumption|].
 assert (4^(m+2)<=4^(height (Q-16*b)-1)) by (apply Nat.pow_le_mono_r;lia).
 lia.
Qed.
Lemma frame_width ka z :
 3<=ka -> z<ka -> 2*S (width ka z)<=PbK ka /\ width ka z<=PL ka 2.
Proof.
 intros K B. unfold width. split.
 - unfold PbK,P0K,lK. pose proof (LpN_lin (ka-1)). lia.
 - pose proof (P3_ka ka K). lia.
Qed.
Definition beyond_five m :=
 forall z,2<=z<m -> windows (m+3) (S z) ucb3 (width (m+3) z).
Theorem frame_covered m irr A b Q :
 2*pairsAt A Q<=cntA m irr -> beyond_five m ->
 covered (m+3) (extraCount b Q).
Proof.
 intros H G z B. pose proof (frame_height m irr A b Q H) as L.
 destruct (frame_width (m+3) z ltac:(lia) ltac:(lia)) as [R T].
 exact (conj R (conj T (G z ltac:(lia)))).
Qed.
End lin3e268_horizon.

Module lin3e270_complete.
Import lin3e41_tow lin3e41_fin lin3e259_block lin3e264_layout lin3e267_class lin3e39_ncfz lin3e257_measured lin3e268_profile lin3e137_cnt
 lin3e268_sizes lin3e268_horizon lin3e270_range lin3e270_land lin3e270_merge.
Local Open Scope nat_scope.
Local Opaque lin3e38_lvl.PL windows.
Theorem higher_windows ka i :
 3<=ka -> 3<=i -> windows ka i ucb3 (span ka i).
Proof.
 intros K I0. exact (conj (higher_landing ka i K I0) (higher_merge ka i K I0)).
Qed.
Theorem windows_all_levels m : beyond_five m.
Proof.
 intros z [L U]. replace (width (m+3) z) with (span (m+3) (S z))
   by (unfold width,span;lia).
 apply higher_windows;lia.
Qed.
Theorem level_profile m irr Q A b a j w v x u y :
 let ka:=m+3 in
 2*pairsAt A Q<=cntA m irr ->
 TowD (layout (lowD ka v) (d3K ka x u y) (higher ka a j w) b Q).
Proof.
 intros ka L. apply all_sizes;[unfold ka;lia|].
 exact (frame_covered m irr A b Q L (windows_all_levels m)).
Qed.
Local Opaque lin3e221_start.count5 cntA extraCount.
End lin3e270_complete.

Module lin3e273_local.
Import lin3e9_unit lin3e41_tow lin3e38_up lin3e34_tr lin3e257_exit lin3e257_gate lin3e257_budget lin3e257_link lin3e258_forecast lin3e261_pay
 lin3e263_scheme lin3e263_rule lin3e257_div lin3e229_hit lin3e230_cost lin3e273_merge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition landing d x g :=
 let P:=dP d in let Y:=hitValue P x (Z.of_N g) in let n:=(2*S P+2)%nat in
 0<=Y /\ 2*Y<=5*4^Z.of_nat n /\
 gate n (dkc d) (djc d) (dkk d) (Z.to_N Y mod 4^N.of_nat (S (djc d)))=true.
Definition funds d x g gf :=
 let P:=dP d in
 landing d x g /\ 0<=thirdGap P gf /\
 2<=token P x g /\ B0of P (dM d)<=token P x g-2.
Definition payable d r (v:fields) :=
 let '(n,_,a,b):=v in let x:=outR d r n in
 x<=dM d /\ match a,b with
 | Some g,Some gf=>funds d x g gf
 | _,_=>True end.
Lemma paid_free d mode Q s r :
 dated mode Q (brief s) -> fullAt Q=false -> payable d r (brief s) ->
 localOK d r (brief s).
Proof.
 intros (_ & P & _) C. unfold fullAt in C. apply Nat.eqb_neq in C.
 rewrite <-P,brief_phase in C.
 destruct s as [[[n G] [g|]] [gf|]];[exfalso;exact (C eq_refl)|..];exact (fun h=>h).
Qed.
Local Opaque outR token bill KR thirdGap.
Lemma paid_room d r rs G g gf :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 let x:=last (newLv (KR (dP d)) r rs) 0 in
 LvD d -> InvLd d s -> Firstd d r rs -> payable d r v ->
 roomR d r (length rs) /\ x=outR d r (length rs) /\ funds d x g gf /\
 2<=payment d r v /\ B0of (dP d) (dM d)<=Z.of_N (Z.to_N (payment d r v)-2).
Proof.
 intros s v x D I0 F B.
 pose proof (proj2 (scalar_room d s r D I0 F) (proj1 B)) as C.
 assert (E:x=outR d r (length rs)) by exact (scalar_exit d s r D I0 F).
 assert (H:funds d (outR d r (length rs)) g gf) by exact (proj2 B).
 destruct (proj2 (proj2 H)) as [A R].
 change (2<=payment d r v) in A.
 change (B0of (dP d) (dM d)<=payment d r v-2) in R.
 refine (conj C (conj E (conj _ (conj A _))));[rewrite E;exact H|lia].
Qed.
Lemma paid_forecast d e rs G g gf z u r :
 let s:lst:=(rs,G,Some g,Some gf) in
 LvD d -> ChD d e -> InvLd d s -> Firstd d r rs -> initialD d e s z u ->
 payable d r (brief s) -> forecast d r (brief s)=u.
Proof.
 intros s D C H F B A.
 destruct (paid_room d r rs G g gf D H F A) as (M & X & T & _).
 pose proof (proj1 (routed d e rs G g gf z r u D C B F M (proj1 (proj2 (proj2 T))))) as E.
 rewrite X in E. exact E.
Qed.
End lin3e273_local.

Module lin3e273_row.
Import lin3e20_zone lin3e27_law lin3e41_tow lin3e38_up lin3e34_tr lin3e255_clock lin3e255_tick lin3e257_gate lin3e257_budget lin3e257_link
 lin3e258_forecast lin3e261_pay lin3e257_div lin3e30_e2c lin3e35_cst lin3e273_level lin3e30_carry lin3e273_local.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition acts d ds r s t out :=
 TowD (d::ds) -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 TInv (d::ds) out /\
 (exists z t', out=z::t' /\ match rsOf z with []=>True | x::_=>x=r end) /\
 forall X, AscV (dP d) (Z.of_N X) r (zoneT (d::ds) (s::t) []) X (zoneT (d::ds) out []).
Lemma tick_acts d ds r s t out :
 tick (d::ds) r (s::t) out -> acts d ds r s t out.
Proof.
 intros B D H F. destruct (after_tick _ _ _ _ _ _ D H F B) as [I0 J].
 split;[exact I0|]. split;[exact J|]. intro X.
 exact (proj1 (upT_ok closedTop (d::ds) _ D eq_refl ltac:(intros;discriminate)
    _ _ _ _ _ _ _ (token_independent _ _ _ _ _ _ X B) H F)).
Qed.
Definition above d r v z z' :=
 AscV (Pnx (dP d)) (payment d r v) (forecast d r v) z
   (Z.to_N (payment d r v)) z'.
Local Opaque outR token bill lin3e9_unit.KR lin3e230_cost.thirdGap lin3e229_hit.hitValue.
Theorem paid_row d r rs G g gf z z' :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in let P:=dP d in
 let post:=retained d r rs v in
 LvD d -> InvLd d s -> Firstd d r rs -> payable d r v -> above d r v z z' ->
 InvLd d post /\
 (match rsOf post with []=>True|x::_=>x=r end) /\
 forall X, AscV P (Z.of_N X) r (lvOf P s::z) X (lvOf P post::z').
Proof.
 intros s v P post D H F B U.
 destruct (paid_room _ _ _ _ _ _ D H F B) as (C & E & (L & M & _) & A & R).
 fold P in E,L,M. fold s v in A,R.
 set (x:=outR d r (length rs)) in *.
 assert (K:G=(6*lin3e0_fastphi.LpF P)%N).
 { exact (GI_L6a P (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) rs G g (Some gf) H). }
 subst G. rewrite E in L. destruct L as (Y & J & W).
 destruct (exact_fees P x g) as [EX EB].
 assert (V:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 assert (Act:forall X, AscV P X r (lvOf P s::z) (Z.to_N X) (lvOf P post::z') /\
    InvLd d post /\ match rsOf post with []=>True | a::_=>a=r end).
 { intro X.
   pose proof (carry_level (dcl d) P (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d)
     (dent d) (dk0 d) (dD0 d) D X r rs g gf z (dkc d) (djc d) (dkk d)
     (Z.to_N (payment d r v)) z' H F C) as T.
   cbv zeta in T.
   change (last (newL P r rs) 0=x) in E. rewrite E in T.
   exact (T Y J W M V (payment d r v) (bill P x g/15) EX EB U R). }
 split;[exact (proj1 (proj2 (Act 0)))|]. split;[exact (proj2 (proj2 (Act 0)))|].
 intro X. pose proof (proj1 (Act (Z.of_N X))) as T. rewrite N2Z.id in T. exact T.
Qed.
End lin3e273_row.

Module lin3e273_birth.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e41_cyc lin3e257_budget lin3e258_forecast lin3e261_last lin3e261_birth lin3e261_pay lin3e40_lvg
 lin3e273_local lin3e273_row lin3e30_carry.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma born_link d e xs G s :
 LvD d -> InvLd d (xs,G,None,None) ->
 joins d e xs G=true -> rsOf s=[] ->
 LKd d [e] (xs,G,None,None) [s].
Proof.
 intros D I0 J H.
 destruct (linkGB_ok (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D (dh e) (dc e) (dlo e) xs G J)
    as [N B].
 exists (linkR (dP d) (dlam d) (dkap d) xs G). split.
 - exact (linkD_0 _ _ _ _ _ _ _ _ _ _ _ _ _ I0 N B).
 - rewrite H. exact I.
Qed.
Lemma new_row e u a :
 LvD e -> seedRoom e u ->
 AscV (dP e) a u [] (Z.to_N a) [lvOf (dP e) (seedRow e u)] /\
 InvLd e (seedRow e u).
Proof.
 intros D [C B].
 exact (lvG_top (dcl e) (dP e) (dh e) (dc e) (dlam e) (dkap e)
   (dlo e) (dM e) (dent e) (dk0 e) (dD0 e) D a u C B).
Qed.
Local Opaque joins lin3e257_gate.outR payment forecast lin3e9_unit.KR.
Theorem birth_action d e r rs G g gf :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 payable d r v -> birthOK d e r v ->
 acts d [e] r s [] [retained d r rs v;seedRow e (forecast d r v)].
Proof.
 intros s v B (N & S0 & J) (D & C & T) (H & _ & _) F.
 destruct (new_row e _ (payment d r v) (proj1 T) S0) as [U I0].
 assert (Z0:above d r v [] [lvOf (dP e) (seedRow e (forecast d r v))]).
 { unfold above. rewrite <- (proj1 C). exact U. }
 destruct (paid_row d r rs G g gf _ _ D H F B Z0) as (Y & Hd & A).
 destruct (penultimate d s r D H F N) as [Ne W].
 split.
 - split;[exact Y|]. split.
   + apply born_link;[exact D|exact Y|exact (joins_last d e _ _ _ Ne W J)|reflexivity].
   + exact (conj I0 (conj I I)).
 - split;[do 2 eexists;exact (conj eq_refl Hd)|exact A].
Qed.
End lin3e273_birth.

Module lin3e273_lift.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e39_link lin3e257_gate lin3e257_budget lin3e257_link lin3e258_forecast lin3e257_free lin3e261_pay
 lin3e257_counts lin3e273_local lin3e273_row.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma outgoing_link d e ds post z t u :
 ChD d e -> betweenD d e post (scaleR e u) ->
 (match rsOf z with []=>True | x::_=>x=u end) ->
 LKd d (e::ds) post (z::t).
Proof.
 intros (_ & L & K & _) B H.
 exists (scaleR e u). split;[exact B|].
 destruct (rsOf z) as [|x xs];[exact I|].
 unfold scaleR,scG. rewrite L,K,H. reflexivity.
Qed.
Local Opaque outR lin3e9_unit.KR lin3e257_div.token forecast betweenD.
Theorem lift_action d e ds r rs G g gf z t out :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 payable d r v -> acts e ds (forecast d r v) z t out ->
 acts d (e::ds) r s (z::t) (retained d r rs v::out).
Proof.
 intros s v B U (D & C & T) I0 F.
 pose proof (proj1 I0) as H.
 destruct (link_exists _ _ _ _ _ _ C I0) as (u & J).
 pose proof (paid_forecast d e rs G g gf z u r D C H F J B) as E.
 fold s v in E. subst u.
 destruct (U T (proj2 (proj2 I0)) (initial_first _ _ _ _ _ C J))
    as (I1 & (a & b & -> & Hd) & A).
 destruct (paid_room _ _ _ _ _ _ D H F B) as (M & X & Y & L & _).
 fold s v in L.
 assert (Z0:above d r v (zoneT (e::ds) (z::t) []) (zoneT (e::ds) (a::b) [])).
 { specialize (A (Z.to_N (payment d r v))). rewrite Z2N.id in A by lia.
   unfold above. rewrite <- (proj1 C). exact A. }
 destruct (paid_row d r rs G g gf _ _ D H F B Z0) as (V & Hd0 & R).
 pose proof (proj2 (routed d e rs G g gf z r _ D C J F M
   (proj1 (proj2 (proj2 Y))))) as W.
 rewrite X in W.
 split.
 - split;[exact V|]. split;[|exact I1].
   exact (outgoing_link d e ds _ a b (forecast d r v) C (W V) Hd).
 - split;[do 2 eexists;exact (conj eq_refl Hd0)|exact R].
Qed.
End lin3e273_lift.

Module lin3e273_action.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e257_free lin3e261_pay lin3e263_age lin3e259_linked lin3e259_shape lin3e258_scale
 lin3e257_counts lin3e263_scheme lin3e263_rule lin3e273_local lin3e273_row lin3e273_lift lin3e273_birth lin3e263_tick.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint permitted ds e mode Q r top {struct ds} : Prop :=
 match ds with
 | []=>False
 | d::tail=>
   let v:=valueAt d tail mode Q r top in
   payable d r v /\
   if fullAt Q then
     match tail with
     | []=>older mode=created /\ upperTime mode (Q+1)=1 /\ birthOK d e r v
     | _::_=>omitted mode<=Q/4 /\
         permitted tail e (older mode) (upperTime mode Q) (forecast d r v) top
     end
   else True
 end.
Local Opaque betweenD lin3e259_origin.recover forecast lin3e255_tick.tick localOK birthOK lin3e259_index.clockAt countAt upperTime fullAt.
Theorem timed_action d ds e mode Q r top s t :
 let more:=extra (d::ds) e mode Q in
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 timed (d::ds) (s::t) mode Q top ->
 permitted (d::ds) e mode Q r top ->
 exists out, acts d (ds++more) r s t out /\
 timed (d::ds++more) out mode (Q+1) (topAfter (d::ds) e mode Q r top).
Proof.
 revert d mode Q r s t. induction ds as [|f ds IH];intros d mode Q r s t more D K T F X B.
 - destruct X as (A & -> & <-).
   unfold more. cbn [permitted topAfter extra valueAt] in B |- *.
   destruct B as [L U]. destruct (fullAt Q) eqn:C.
   + destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
     destruct U as (M & P & G0). eexists. split.
     * exact (birth_action d e r rs G g gf L G0).
     * split;[exact (dated_reset d mode Q r rs G g gf A)|].
       rewrite M,P. split;[exact (conj (le_n 1) (conj eq_refl eq_refl))|].
       split;reflexivity.
   + destruct (free_step d mode Q s r (proj1 D) (proj1 T) F A C (paid_free _ _ _ _ _ A C L)) as (H & V & Y & _).
     eexists. split;[exact (tick_acts _ _ _ _ _ _ (slot_tick d [] s [] r H V))|].
     exact (conj Y (conj eq_refl (slot_next d s r (proj1 D) (proj1 T) F H))).
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   pose proof (proj1 (linked_summary d f s u r (proj1 D) K (proj1 Init) F)) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   rewrite P,M in E.
   unfold more. cbn [permitted topAfter extra valueAt] in B |- *.
   rewrite E in B |- *. destruct B as [L U]. destruct (fullAt Q) eqn:C.
   + destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
     destruct U as [V R].
     pose proof (paid_forecast d f rs G g gf z u r (proj1 D) J (proj1 T) F Init L) as W.
     rewrite <-W in Init.
     destruct (IH f (older mode) (upperTime mode Q) _ z t (proj2 (proj2 D))
       (proj2 (proj2 (proj2 J))) (proj2 (proj2 T)) (initial_first _ _ _ _ _ J Init) Y R)
       as (out & Act & Next).
     eexists. split.
     * exact (lift_action d f _ r rs G g gf z t out L Act).
     * split;[exact (dated_reset d mode Q r rs G g gf A)|].
       rewrite (next_full mode Q (proj1 (Nat.eqb_eq _ _) C) V). exact Next.
   + destruct (free_step d mode Q s r (proj1 D) (proj1 T) F A C (paid_free _ _ _ _ _ A C L)) as (H & V & Z0 & Eq).
     rewrite app_nil_r. eexists. split;[exact (tick_acts _ _ _ _ _ _ (slot_tick d (f::ds) s (z::t) r H V))|].
     split;[exact Z0|]. rewrite Eq. exact Y.
Qed.
End lin3e273_action.

Module lin3e273_relay.
Import lin3r_rules lin3e41_tow lin3e38_up lin3e255_tick lin3e263_age lin3e258_scale lin3e263_scheme lin3e263_rule lin3e273_row lin3e259_block
 lin3e273_action lin3e255_base lin3e223_cycle lin3e221_loop lin3e228_capacity lin3e228_free lin3e228_loop lin3e227_relay lin3e223_place lin3e38_k2
 lin3e263_live.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma base_action n N k i t l Rt a b e tail s u ss' c j :
 let ka:=level n in let ds:=root ka a b e::tail in
 TowD ds -> acts (root ka a b e) tail (balanceAt ka i t) s u ss' ->
 window ka i t j -> 2*fourMore k<=N ->
 TowerAt n N k i t l Rt ds (s::u) c ->
 exists dst, c -[tm]->+ dst /\
 TowerAt n N (fourMore k) (nextEight i) (twoExtra t) l Rt ds ss' dst.
Proof.
 intros ka ds D E W J (T & Al & R).
 destruct (E D T (proj2 Al)) as (T' & (s' & u' & -> & Head) & A).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_fits _ _ _ _ _ (proj1 R) (proj1 (proj2 (proj2 R))) W) as F.
 assert (B:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 pose proof (align_next _ _ _ _ K (proj1 (proj2 (proj2 (proj2 R)))) B (proj1 T') Head) as U.
 assert (Z0:upperStep ka i t (zoneT ds (s::u) []) (zoneT ds (s'::u') [])).
 { intros x y _. exact (A (bigToken x y)). }
 destruct (relay_step n N k i t _ l _ _ Rt c J F (le_n _) M Z0 R)
    as (mid & dst & w & _ & P & Q & Next).
 exists dst.
 exact (conj (progress_trans _ _ _ _ P Q) (conj T' (conj U Next))).
Qed.
Local Opaque buildAt timed TInv Aligned balanceAt extra permitted topAfter.
Theorem live_action n N l Rt a b w tail e A h skip Q top c j :
 let ka:=level n in let ds:=root ka a b w::tail in let mode:=established A h skip in
 let r:=currentR ka A Q in let larger:=ds++extra ds e mode Q in
 2<=A -> TowD larger -> window ka (indexAt A Q) (waitingAt A Q) j ->
 2*pairsAt A (Q+1)<=N -> permitted ds e mode Q r top ->
 LiveInv n N l Rt ds A h skip Q top c ->
 2*pairsAt A (Q+1)=2*pairsAt A Q+8 /\
 exists dst, c -[tm]->+ dst /\
 LiveInv n N l Rt larger A h skip (Q+1) (topAfter ds e mode Q r top) dst.
Proof.
 intros ka ds mode r larger B D W J C H.
 assert (K:fixedClass (root ka a b w)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 assert (P:pairsAt A (Q+1)=fourMore (pairsAt A Q)) by (unfold pairsAt,fourMore;lia).
 assert (I1:indexAt A (Q+1)=nextEight (indexAt A Q)) by (unfold indexAt,pairsAt,nextEight;lia).
 assert (T1:waitingAt A (Q+1)=twoExtra (waitingAt A Q)) by (unfold waitingAt,twoExtra;lia).
 split;[unfold pairsAt;lia|]. rewrite P in J.
 unfold LiveInv in H. fold ka mode r in H.
 set (ss:=buildAt ds mode Q r top) in H. destruct H as (X & U).
 destruct (extra_tower _ _ _ _ _ _ _ ds ss e mode Q top _ D X U) as (D0 & V).
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 assert (F:Firstd (root ka a b w) r (rsOf s)) by exact (proj2 (proj1 (proj2 U))).
 destruct (timed_action (root ka a b w) tail e mode Q r top s t D0 K (proj1 U) F X C)
    as (out & Y & Z0).
 destruct (base_action n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt
    a b w (tail++extra ds e mode Q) s t out c j D Y W J V) as (dst & Path & R).
 exists dst. split;[exact Path|].
 refine (enter_live n N l Rt a b w (tail++extra ds e mode Q) out A h skip (Q+1) _ dst D Z0 _).
 rewrite P,I1,T1. exact R.
Qed.
End lin3e273_relay.

Module lin3e276_trail.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e11_inv lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge lin3e40_cross lin3e34_tr
 lin3e41_tow lin3e40_lvg.
Local Open Scope Z_scope.
Definition left_labels P rs r s n Bs :=
 map Z.of_N (rev Bs)=Z.of_N (6+3*s+n)::
 map (fun x=>KR P+6-3*x) (removelast (newL P r rs)).
Lemma through_row d r rs g gf s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in
 let x:=last (newL P r rs) 0 in let E:=(2*S P+2)%nat in
 LvD d -> InvLd d (rs,L,Some g,Some gf) -> Firstd d r rs ->
 capS (dlam d) (dkap d) (dM d) r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b h /\
 mergeB (S P) a b h (dtsN P)=Some (E,rho,m) /\
 left_labels P rs r s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true.
Proof.
 intros P L x E D (T & _) F C S0 R.
 pose proof D as A.
 destruct A as (HP & _ & (Hok & Hr & He) & LO & _ & _ & HD & W & B & D0 & DM & _ & _ & _ & J).
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ D rs r L T F C J)
   as (V & _ & _ & Q & X & M & Z0 & _).
 fold P in Q,X,M,Z0,V,D0,DM,HP,B. fold x in X,M,Z0.
 assert (Band:0<=dD0 d+4*x<=4^Z.of_nat P) by (clear - LO D0 DM Z0;lia).
 rewrite <-R in V.
 pose proof (mergeU_core (dcl d) Hok Hr He P HP (dent d) (dk0 d) (dh d) (dc d)
    (KR P) (dD0 d) eq_refl HD W B (gapsOf P rs) s n G S0 V) as U.
 cbv zeta in U. rewrite R,Q,X in U.
 destruct (U Band M) as (Bs & a & b & rho & m & Y & O & I0 & A & Z1).
 exists Bs,a,b. eexists. exists rho,m.
 exact (conj Y (conj O (conj Z1 (conj I0 A)))).
Qed.
End lin3e276_trail.

Module lin3e276_value.
Import lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e9_unit lin3e16_child lin3e19_cert lin3e20_zone lin3e27_merge lin3e237_value lin3e257_div.
Local Open Scope Z_scope.
Lemma child_account P x g rho m ct s inc :
 let q:=S (Pnx P) in let E:=(2*S P+2)%nat in
 (4100<=g)%N ->
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true ->
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true ->
 childChk (pc3 P) rho (g-4) ct=Some (q,s,4%nat,inc,debc (pc3 P)) ->
 (s<=2*LpN q)%N ->
 15*psi (FO q tE) s=price3 P x g /\
 Z.of_N (6+3*s+(inc+m))=token P x g.
Proof.
 intros q E H O M C T.
 destruct (child_value _ _ _ _ _ _ _ _ _ C T) as (_ & V & I).
 assert (A:E=S (pc3 P)) by (unfold E,pc3;lia).
 rewrite <-A in V,I. rewrite N2Z.inj_sub in V,I by lia.
 change (Z.of_N 4) with 4 in V,I. change (Z.of_nat 4) with 4 in V,I.
 rewrite M,Z.sub_diag,Z.mul_0_r,Z.sub_0_r in V.
 change (15*psi (FO q tE) s=price3 P x g) in V. split;[exact V|].
 pose proof (psiE_cells E rho) as Y. pose proof (psiO_cells q s) as Z0.
 rewrite M in Y. pose proof (proj1 (exact_fees P x g)) as B.
 unfold yield3 in B. lia.
Qed.
End lin3e276_value.

Module lin3e276_enter.
Import lin3e41_tow lin3e230_enter lin3e229_hit lin3e237_value lin3e257_div lin3e257_gate lin3e257_budget lin3e273_merge lin3e273_local lin3e30_e2c
 lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3r13_psi lin3e9_unit lin3e9_inv
 lin3e17_valb lin3e20_asc lin3e20_zone lin3e27_law lin3e34_tr.
Local Open Scope Z_scope.
Definition measured_child P x g u m :=
 (u<=2*LpN (S (Pnx P)))%N /\
 15*psi (FO (S (Pnx P)) tE) u=price3 P x g /\
 Z.of_N (6+3*u+m)=token P x g.
Local Opaque outR token bill KR thirdGap hitValue price3.
Theorem paid_child d r rs G g gf s n Y :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 LvD d -> InvLd d row -> Firstd d r rs -> payable d r (brief row) ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m, left_labels P rs r s n Bs /\ ge2 Bs /\
 measured_child P x g u m /\
 forall l Rt, upAt P l s n Y (denZ P [lvOf P row] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros row P x D H F B S0 R.
 destruct (paid_room _ _ _ _ _ _ D H F B) as (C & E & (A & U & _) & _).
 assert (J:G=(6*lin3e0_fastphi.LpF P)%N).
 { exact (GI_L6a P (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) rs G g (Some gf) H). }
 subst G. rewrite E in A. destruct A as (L & V & W).
 destruct (through_row d r rs g gf s n Y D H F C S0 R)
   as (Bs & a & b & h & rho & m & X & M & Z0 & O & Q).
 assert (HP:(2<=P)%nat) by exact (proj1 D).
 assert (Hg:(4100<=g)%N) by exact (proj2 (proj2 H)).
 change (last (newL P r rs) 0=x) in E. fold P in M,O,Q. rewrite E in O,Q.
 destruct (mergeB_ok _ _ _ _ _ _ _ _ 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 assert (J:(2*S P+2)%nat=S (pc3 P)) by (unfold pc3;lia).
 destruct (gate_sound (pc3 P) _ rho (g-4)%N (hitValue P x (Z.of_N g))
    (dkc d) (djc d) (dkk d) J ltac:(unfold pc3;lia) I ltac:(clear - Hg;lia)
    ltac:(rewrite Q,N2Z.inj_sub by lia;reflexivity) L V W)
    as (ct & u & inc & HC & T).
 assert (Z1:(2*pc3 P+3)%nat=S (Pnx P)) by (unfold pc3,Pnx;lia).
 rewrite Z1 in HC,T. rewrite J in M.
 assert (HU:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 exists Bs,u,(inc+m)%N.
 refine (conj Z0 (conj (proj1 X) (conj (conj T (child_account P x g rho m ct u inc Hg O Q HC T)) _))).
 exact (enter_child P s n Y _ g gf Bs a b h rho m ct u inc
    ltac:(clear - HP;lia) X M Hg HC U HU).
Qed.
End lin3e276_enter.

Module lin3e280_gap.
Import lin3e276_enter lin3e258_forecast lin3e41_tow lin3b2_rle lin3e9_unit lin3e11_inv lin3e38_up lin3e257_gate lin3e257_budget lin3e276_trail
 lin3e9_inv lin3e20_zone lin3e30_lv2 lin3e34_tr lin3e9_ret lin3e223_place lin3e261_pay.
Local Open Scope nat_scope.
Definition restored P r rs a Rt :=
 let ys:=removelast (newL P r rs) in
 runsZ P [(gapsOf P ys++[(a-2)%N],None,None)] Rt.
Lemma restore_row P d rs u x Bs a Rt :
 left_labels P rs d u x Bs ->
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rt 0inf)=
 [S0]^^(N.to_nat (bigToken u x-2)) *>
 den (restored P d rs a Rt) 0inf.
Proof.
 intros E. unfold left_labels in E.
 set (ys:=removelast (newL P d rs)) in *.
 assert (J:map Z.of_N (rev Bs)++[Z.of_N a]=Z.of_N (bigToken u x)::
   (map (fun v=>(KR P+6-3*v)%Z) ys++[Z.of_N a])) by (rewrite E;reflexivity).
 destruct (newGs_vals Bs a _ _ J) as (A & B).
 apply N2Z.inj in A.
 rewrite gapsR_new,A,B,map_app,map_map. cbn [map].
 assert (D:map (fun v=>Z.to_N (KR P+6-3*v-2)) ys=gapsOf P ys).
 { unfold gapsOf. apply map_ext. intro v. f_equal. lia. }
 rewrite D. replace (Z.to_N (Z.of_N a-2)) with (a-2)%N by lia.
 change ([S0]^^(N.to_nat (bigToken u x-2)) *> trailR (gapsOf P ys++[(a-2)%N]) (den Rt 0inf)=
    [S0]^^(N.to_nat (bigToken u x-2)) *> denZ P [(gapsOf P ys++[(a-2)%N],None,None)] Rt).
 rewrite denZ_cons. reflexivity.
Qed.
Definition coin d r s := Z.to_N (payment d r (brief s)).
Fixpoint rebuild ds ss r a Rt {struct ds} :=
 match ds,ss with
 | d::t,s::u=>
   let R:=rebuild t u (forecast d r (brief s)) a Rt in
   let tag:=match t with []=>a | _::_=>coin d r s end in
   restored (dP d) r (rsOf s) tag R
 | _,_ => Rt
 end.
Local Opaque outR.
Lemma child_coin d r rs G g gf u m :
 let s:lst:=(rs,G,Some g,Some gf) in
 measured_child (dP d) (outR d r (length rs)) g u m ->
 bigToken u m=coin d r s.
Proof.
 intros s (_ & _ & H).
 change (Z.of_N (bigToken u m)=payment d r (brief s)) in H.
 unfold coin. rewrite <-H. symmetry. apply N2Z.id.
Qed.
End lin3e280_gap.

Module lin3e281_clear.
Import lin3e11_inv lin3e257_forget lin3e257_budget lin3e263_scheme lin3e263_rule lin3e41_tow lin3e34_tr lin3e280_gap lin3e258_forecast lin3e259_shape
 lin3e8_arith lin3e38_up lin3e257_link lin3e261_pay lin3e263_tick lin3e20_zone.
Local Open Scope nat_scope.
Definition empty_row d r st a : lst :=
 (removelast (newL (dP d) r (rsOf st)),(a-2)%N,None,None).
Definition empty_top top a : fields := (markers top,(a-2)%N,None,None).
Fixpoint cleared ds ss r a {struct ds} : list lst :=
 match ds,ss with
 | d::t,s::u=>
   let tag:=match t with []=>a | _::_=>coin d r s end in
   empty_row d r s tag::cleared t u (forecast d r (brief s)) a
 | _,_=>[]
 end.
Fixpoint install ds ss R {struct ds} :=
 match ds,ss with
 | d::t,s::u=>runsZ (dP d) [lvOf (dP d) s] (install t u R)
 | _,_=>R
 end.
Lemma installed ds ss r a R :
 install ds (cleared ds ss r a) R=rebuild ds ss r a R.
Proof.
 revert ss r. induction ds as [|d t IH];intros [|s u] r;try reflexivity.
 cbn [cleared install rebuild]. rewrite IH. reflexivity.
Qed.
Lemma empty_fields d r s a :
 brief (empty_row d r s a)=empty_top (brief s) a.
Proof.
 unfold empty_row,empty_top,newL. cbn [brief].
 rewrite removelast_length,trR_length,length_map,marker_brief. reflexivity.
Qed.
Lemma empty_dated d r s a mode Q :
 dated mode Q (brief s) -> fullAt Q=true ->
 dated mode (Q+1) (brief (empty_row d r s a)).
Proof.
 intros A C. rewrite empty_fields.
 destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
 pose proof (dated_reset d mode Q r rs G g gf A) as E.
 unfold dated in E |- *. cbv zeta in E.
 destruct E as (T & P & M).
 split;[exact T|]. split;[exact P|].
 unfold retained,returnedD in M. cbn [brief markers] in M.
 unfold newLv in M. rewrite removelast_length,trR_length,length_map in M. exact M.
Qed.
End lin3e281_clear.

Module lin3e281_clock.
Import lin3e263_age lin3e263_rule lin3e263_period.
Local Open Scope nat_scope.
Definition request_time h b k := firstTime h b + k*4^h.
Theorem requests d f ds e A b Q :
 let h:=length (d::f::ds) in
 16*b<=Q ->
 (extra (d::f::ds) e (established A 1 b) Q=[e] <->
   exists k,Q=request_time h b k).
Proof.
 intros h L. rewrite growth_period by exact L. fold h.
 assert (P:0<4^h) by (pose proof (Nat.pow_nonzero 4 h ltac:(lia));lia).
 unfold request_time,firstTime. split.
 - intros [[|k] H];[lia|]. exists k. rewrite Nat.mul_succ_l in H. lia.
 - intros [k E]. exists (S k). rewrite Nat.mul_succ_l. lia.
Qed.
End lin3e281_clock.

Module lin3e282_row.
Import lin3e41_tow lin3e38_up lin3e257_gate lin3e34_tr lin3e281_clear lin3e40_lvg lin3e27_inv.
Local Open Scope nat_scope.
Definition reserve d a := (B0of (dP d) (dM d)<=Z.of_N (a-2))%Z.
Fixpoint top_reserve ds a : Prop :=
 match ds with
 | []=>False
 | d::t=>match t with []=>reserve d a | _::_=>top_reserve t a end
 end.
Definition begins st r := match rsOf st with []=>True | x::_=>x=r end.
Local Opaque B0of lin3e9_unit.KR lin3e20_zone.Pnx outR.
Lemma row_link d r s a :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) -> roomR d r (length (rsOf s)) ->
 reserve d a -> InvLd d (empty_row d r s a) /\ begins (empty_row d r s a) r.
Proof.
 intros D H F C Y.
 pose proof (crossG_core _ _ _ _ _ _ _ _ _ _ _ D (rsOf s) r 4096%N (proj1 H) F
   C (N.le_refl _)) as P.
 cbv zeta in P. destruct P as (_ & V & _ & _ & _ & _ & _ & _ & _ & tl & E).
 split.
 - split;[|exact Y]. unfold empty_row. cbn [fst].
   rewrite removelast_firstn_len. apply TrGL_firstn. exact V.
 - unfold begins,empty_row. cbn [rsOf fst]. rewrite E. apply hd_removelast.
Qed.
End lin3e282_row.

Module lin3e283_age.
Import lin3e259_index lin3e263_age lin3e263_rule.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Record stamp := Stamp { source : origin; before : nat; lag : nat }.
Definition over z := Stamp (older (source z)) (pred (before z)) (lag z).
Definition lost z := omitted (source z)+match before z with 0=>lag z | _=>0 end.
Definition age z Q := Q/4-lost z.
Lemma age_lower m n s Q : age (Stamp m (S n) s) Q=upperTime m Q.
Proof. unfold age,lost,upperTime. cbn [source before]. rewrite Nat.add_0_r. reflexivity. Qed.
Lemma age_free z Q : fullAt Q=false -> age z (Q+1)=age z Q.
Proof.
 unfold fullAt. rewrite Nat.eqb_neq. intro H.
 unfold age. rewrite <-count_up.
 rewrite (Nat.div_small (clockAt Q+1) 4);[lia|].
 pose proof (Nat.mod_upper_bound Q 4 ltac:(lia)). unfold clockAt in *. lia.
Qed.
Lemma age_full z Q : fullAt Q=true -> lost z<=Q/4 ->
 age z (Q+1)=age z Q+1.
Proof.
 unfold fullAt,age. rewrite Nat.eqb_eq. intros H L. rewrite <-count_up,H.
 change ((3+1)/4) with 1. lia.
Qed.
End lin3e283_age.

Module lin3e283_scheme.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_budget lin3e258_forecast lin3e259_index lin3e257_free lin3e263_age lin3e259_origin lin3e259_linked
 lin3e259_trail lin3e259_shape lin3e258_scale lin3e257_counts lin3e263_scheme lin3e283_age.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint scheduled (ds:list ldat) (ss:list lst) z Q top {struct ds} : Prop :=
 match ds,ss with
 | _::tail,s::t=>
   dated (source z) Q (brief s) /\
   match tail with
   | []=>t=[] /\ brief s=top
   | _::_=>scheduled tail t (over z) (age z Q) top
   end
 | _,_=>False
 end.
Fixpoint rows_at ds z Q r top {struct ds} : list lst :=
 match ds with
 | []=>[]
 | d::tail=>rebuildOne d r (valueAt d tail (source z) Q r top)::
   rows_at tail (over z) (age z Q)
     (incoming d (clockAt Q) (countAt (source z) Q) r) top
 end.
Lemma schedule_length ds ss z Q top :
 scheduled ds ss z Q top -> length ds=length ss.
Proof.
 revert ss z Q. induction ds as [|d ds IH];intros [|s ss] z Q T;try contradiction.
 destruct T as [_ T]. destruct ds;[destruct T as [-> _];reflexivity|].
 exact (f_equal S (IH _ _ _ T)).
Qed.
Lemma old_dates ds ss m n s Q top :
 length ds<=S n ->
 (scheduled ds ss (Stamp m n s) Q top <-> timed ds ss m Q top).
Proof.
 revert ss m n Q. induction ds as [|d ds IH]; intros [|w t] m n Q L; try reflexivity.
 destruct ds as [|f ds];[reflexivity|].
 destruct n as [|n];[cbn in L;lia|].
 cbn [scheduled timed]. rewrite age_lower. apply and_iff_compat_l.
 exact (IH t (older m) n _ (le_S_n _ _ L)).
Qed.
Local Opaque incoming recover clockAt countAt rebuildOne betweenD.
Theorem rows_exact d ds s t m Q r top :
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 scheduled (d::ds) (s::t) m Q top ->
 rows_at (d::ds) m Q r top=s::t.
Proof.
 revert d s t m Q r. induction ds as [|f ds IH];intros d s t m Q r D K T F X.
 - destruct X as (_ & -> & <-). exact (f_equal (fun z=>[z]) (one_exact d r s (proj1 D) (proj1 T) F)).
 - destruct X as ((_ & P & M) & Y).
   destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as C.
   destruct (link_exists _ _ _ _ _ _ C T) as (u & L).
   destruct (linked_summary d f s u r (proj1 D) K (proj1 L) F) as [B U].
   rewrite brief_phase in P. rewrite marker_brief in M. rewrite P,M in B,U.
   change (rebuildOne d r (recover d (clockAt Q) (countAt (source m) Q) r)::
      rows_at (f::ds) (over m) (age m Q)
        (incoming d (clockAt Q) (countAt (source m) Q) r) top=s::z::t).
   rewrite B,U,(one_exact d r s (proj1 D) (proj1 T) F). f_equal.
   exact (IH f z t _ _ _ (proj2 (proj2 D)) (proj2 (proj2 (proj2 C)))
      (proj2 (proj2 T)) (initial_first _ _ _ _ _ C L) Y).
Qed.
End lin3e283_scheme.

Module lin3e283_test.
Import lin3e41_tow lin3e257_budget lin3e258_forecast lin3e261_birth lin3e261_pay lin3e263_age lin3e263_scheme lin3e263_rule lin3e273_local
 lin3e283_age.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint appendRow (ds:list ldat) (e:ldat) mode Q {struct ds} :=
 match ds with
 | []=>[e]
 | _::tail=>if fullAt Q then appendRow tail e (over mode) (age mode Q) else []
 end.
Fixpoint newFields ds e mode Q r top {struct ds} :=
 match ds with
 | []=>brief (seedRow e r)
 | d::tail=>
   let v:=valueAt d tail (source mode) Q r top in
   if fullAt Q then newFields tail e (over mode) (age mode Q) (forecast d r v) top
   else match tail with []=>localNext d r v | _::_=>top end
 end.
Fixpoint canPay ds e mode Q r top {struct ds} : Prop :=
 match ds with
 | []=>False
 | d::tail=>
   let v:=valueAt d tail (source mode) Q r top in
   payable d r v /\
   if fullAt Q then
     match tail with
     | []=>source (over mode)=created /\ age mode (Q+1)=1 /\ birthOK d e r v
     | _::_=>lost mode<=Q/4 /\
         canPay tail e (over mode) (age mode Q) (forecast d r v) top
     end
   else True
 end.
Lemma append_cases ds e z Q : appendRow ds e z Q=[] \/ appendRow ds e z Q=[e].
Proof.
 revert z Q. induction ds as [|d t IH];intros z Q;[right;reflexivity|].
 cbn [appendRow]. destruct (fullAt Q);[apply IH|left;reflexivity].
Qed.
End lin3e283_test.

Module lin3e283_action.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e258_forecast lin3e257_free lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts
 lin3e263_scheme lin3e263_rule lin3e273_local lin3e273_row lin3e273_lift lin3e273_birth lin3e263_tick lin3e283_age lin3e283_scheme lin3e283_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque betweenD lin3e259_origin.recover forecast lin3e255_tick.tick localOK lin3e261_pay.birthOK lin3e259_index.clockAt lin3e263_age.countAt age
 fullAt.
Theorem scheduled_action d ds e mode Q r top s t :
 let more:=appendRow (d::ds) e mode Q in
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 scheduled (d::ds) (s::t) mode Q top ->
 canPay (d::ds) e mode Q r top ->
 exists out, acts d (ds++more) r s t out /\
 scheduled (d::ds++more) out mode (Q+1) (newFields (d::ds) e mode Q r top).
Proof.
 revert d mode Q r s t. induction ds as [|f ds IH];intros d mode Q r s t more D K T F X B.
 - destruct X as (A & -> & <-).
   unfold more. cbn [canPay newFields appendRow valueAt] in B |- *.
   destruct B as [L U]. destruct (fullAt Q) eqn:C.
   + destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
     destruct U as (M & P & G0). eexists. split.
     * exact (birth_action d e r rs G g gf L G0).
     * split;[exact (dated_reset d (source mode) Q r rs G g gf A)|].
       rewrite P. split;[unfold dated;rewrite M|].
       exact (conj (le_n 1) (conj eq_refl eq_refl)).
       split;reflexivity.
   + destruct (free_step d (source mode) Q s r (proj1 D) (proj1 T) F A C (paid_free _ _ _ _ _ A C L)) as (H & V & Y & _).
     eexists. split;[exact (tick_acts _ _ _ _ _ _ (slot_tick d [] s [] r H V))|].
     exact (conj Y (conj eq_refl (slot_next d s r (proj1 D) (proj1 T) F H))).
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   pose proof (proj1 (linked_summary d f s u r (proj1 D) K (proj1 Init) F)) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   rewrite P,M in E.
   unfold more. cbn [canPay newFields appendRow valueAt] in B |- *.
   rewrite E in B |- *. destruct B as [L U]. destruct (fullAt Q) eqn:C.
   + destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
     destruct U as [V R].
     pose proof (paid_forecast d f rs G g gf z u r (proj1 D) J (proj1 T) F Init L) as W.
     rewrite <-W in Init.
     destruct (IH f (over mode) (age mode Q) _ z t (proj2 (proj2 D))
       (proj2 (proj2 (proj2 J))) (proj2 (proj2 T)) (initial_first _ _ _ _ _ J Init) Y R)
       as (out & Act & Next).
     eexists. split.
     * exact (lift_action d f _ r rs G g gf z t out L Act).
     * split;[exact (dated_reset d (source mode) Q r rs G g gf A)|].
       rewrite (age_full mode Q C V). exact Next.
   + destruct (free_step d (source mode) Q s r (proj1 D) (proj1 T) F A C (paid_free _ _ _ _ _ A C L)) as (H & V & Z0 & Eq).
     rewrite app_nil_r. eexists. split;[exact (tick_acts _ _ _ _ _ _ (slot_tick d (f::ds) s (z::t) r H V))|].
     split;[exact Z0|]. rewrite (age_free mode Q C). exact Y.
Qed.
End lin3e283_action.

Module lin3e283_live.
Import lin3e41_tow lin3e255_tick lin3e263_age lin3e259_block lin3e261_extend lin3e255_base lin3e221_loop lin3e38_k2 lin3e263_live lin3e283_age
 lin3e283_scheme lin3e283_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition DatedInv n N l Rt ds A mode Q top c :=
 let ss:=rows_at ds mode Q (currentR (level n) A Q) top in
 scheduled ds ss mode Q top /\
 TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c.
Local Opaque rows_at scheduled TInv lin3e228_free.Aligned lin3e227_relay.balanceAt.
Lemma enter_dated n N l Rt a b w tail ss A mode Q top c :
 let ka:=level n in let ds:=root ka a b w::tail in
 TowD ds -> scheduled ds ss mode Q top ->
 TowerAt n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss c ->
 DatedInv n N l Rt ds A mode Q top c.
Proof.
 intros ka ds D X U. destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 unfold DatedInv. fold ka.
 pose proof (rows_exact (root ka a b w) tail s t mode Q (currentR ka A Q)
    top D (hres2_K ka ltac:(unfold ka,level;lia)) (proj1 U) (proj2 (proj1 (proj2 U))) X) as E.
 fold ds in E. rewrite E. exact (conj X U).
Qed.
Lemma extra_dated n N k i t l Rt ds ss e mode Q top c :
 let larger:=ds++appendRow ds e mode Q in
 TowD larger -> scheduled ds ss mode Q top ->
 TowerAt n N k i t l Rt ds ss c ->
 TowD ds /\ TowerAt n N k i t l Rt larger ss c.
Proof.
 cbv zeta. destruct (append_cases ds e mode Q) as [E|E];rewrite E.
 - rewrite app_nil_r. intros D _ T. exact (conj D T).
 - intros D X (T & F & R).
   destruct (spare_class _ _ e (schedule_length _ _ _ _ _ X) T) as [T' W].
   split;[exact (old_classes _ _ D)|].
   split;[exact T'|]. split;[exact F|]. rewrite W. exact R.
Qed.
Lemma start_clock n N l Rt a j w tail A h skip Q top c m s :
 let ka:=level n in let ds:=root ka a j w::tail in
 length tail<=m -> TowD ds ->
 LiveInv n N l Rt ds A h skip Q top c ->
 DatedInv n N l Rt ds A (Stamp (established A h skip) m s) Q top c.
Proof.
 intros ka ds L D (X & T).
 refine (enter_dated n N l Rt a j w tail _ A _ Q top c D _ T).
 apply (proj2 (old_dates ds _ (established A h skip) m s Q top (le_n_S _ _ L))). exact X.
Qed.
End lin3e283_live.

Module lin3e283_request.
Import lin3e263_age lin3e263_rule lin3e263_period lin3e281_clock lin3e283_age lin3e283_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint final_age m z Q :=
 match m with
 | 0=> age z (Q+1)
 | S t=> final_age t (over z) (age z Q)
 end.
Lemma age_required d ds e z Q r top :
 canPay (d::ds) e z Q r top -> appendRow (d::ds) e z Q=[e] ->
 final_age (length ds) z Q=1.
Proof.
 revert d z Q r. induction ds as [|f ds IH];intros d z Q r.
 - cbn [canPay appendRow]. destruct (fullAt Q);[intros (_ & _ & E & _) _;exact E|discriminate 2].
 - cbn [canPay appendRow]. destruct (fullAt Q);[|discriminate 2].
   intros (_ & _ & C) E. exact (IH f _ _ _ C E).
Qed.
Lemma first_append d ds e m s Q :
 appendRow (d::ds) e (Stamp m (length ds) s) Q=extra (d::ds) e m Q.
Proof.
 revert d m Q. induction ds as [|f ds IH];intros d m Q;[reflexivity|].
 cbn [length appendRow extra]. rewrite age_lower.
 destruct (fullAt Q);[exact (IH f (older m) _)|reflexivity].
Qed.
Definition delayed A b m s := Stamp (established A 1 b) (S m) s.
Theorem delayed_requests d f ds e A b s Q :
 let h:=length (d::f::ds) in let z:=delayed A b (length ds) s in
 16*b<=Q -> (appendRow (d::f::ds) e z Q=[e] <-> exists k,Q=request_time h b k).
Proof.
 intros h z L. unfold z,delayed. change (S (length ds)) with (length (f::ds)).
 rewrite first_append. exact (requests d f ds e A b Q L).
Qed.
Lemma four_floor n : 0<n -> (4*n-1)/4=n-1.
Proof.
 intro H. replace (4*n-1) with (3+(n-1)*4) by lia.
 rewrite Nat.div_add by lia. reflexivity.
Qed.
Lemma created_time m s k :
 final_age m (Stamp created m s) (S k*4^(S m)-1)=S k-s.
Proof.
 induction m as [|m IH].
 - change (age (Stamp created 0 s) (S k*4-1+1)=S k-s).
   unfold age. replace (S k*4-1+1) with (S k*4) by lia. rewrite Nat.div_mul by lia. reflexivity.
 - cbn [final_age]. rewrite age_lower. unfold upperTime.
   change (omitted created) with 0. rewrite Nat.sub_0_r.
   replace (S k*4^S (S m)) with (4*(S k*4^S m)) by (rewrite (Nat.pow_succ_r' 4 (S m));ring).
   rewrite four_floor;[exact IH|]. apply Nat.mul_pos_pos;[lia|].
   pose proof (Nat.pow_nonzero 4 (S m) ltac:(lia)). lia.
Qed.
Lemma request_date A b m s k :
 final_age (S m) (delayed A b m s) (request_time (S (S m)) b k)=S k-s.
Proof.
 assert (P:0<S k*4^m).
 { apply Nat.mul_pos_pos;[lia|]. pose proof (Nat.pow_nonzero 4 m ltac:(lia)). lia. }
 assert (E:request_time (S (S m)) b k=4*(4*(b+S k*4^m))-1).
 { unfold request_time,firstTime. rewrite !Nat.pow_succ_r'.
   replace (k*(4*(4*4^m))) with (16*(k*4^m)) by ring.
   rewrite Nat.mul_succ_l in P |- *. pose proof (Nat.pow_nonzero 4 m ltac:(lia)). lia. }
 rewrite E. unfold delayed. cbn [final_age]. rewrite age_lower.
 unfold upperTime. change (omitted (established A 1 b)) with 0.
 rewrite Nat.sub_0_r,four_floor by lia.
 change (final_age m (Stamp (established (A/4) 0 b) m s) (4*(b+S k*4^m)-1)=S k-s).
 destruct m as [|m].
 - cbn [final_age]. unfold age. replace (4*(b+S k*4^0)-1+1) with ((b+S k)*4)
    by (change (4^0) with 1;lia).
   rewrite Nat.div_mul by lia. change (lost (Stamp (established (A/4) 0 b) 0 s)) with (b+s). lia.
 - cbn [final_age]. rewrite age_lower. unfold upperTime. rewrite four_floor by lia.
   change (omitted (established (A/4) 0 b)) with b.
   replace (b+S k*4^S m-1-b) with (S k*4^S m-1) by lia. exact (created_time m s k).
Qed.
Theorem exact_request d f ds e A b s Q r top :
 let z:=delayed A b (length ds) s in 16*b<=Q ->
 canPay (d::f::ds) e z Q r top ->
 (appendRow (d::f::ds) e z Q=[e] <-> Q=request_time (length (d::f::ds)) b s).
Proof.
 intros z L P. split.
 - intro E. destruct (proj1 (delayed_requests d f ds e A b s Q L) E) as [k H].
   pose proof (age_required d (f::ds) e z Q r top P E) as F.
   unfold z in F. rewrite H in F. cbn [length] in F. rewrite request_date in F.
   replace s with k by lia. exact H.
 - intro E. apply (proj2 (delayed_requests d f ds e A b s Q L)). exists s. exact E.
Qed.
End lin3e283_request.

Module lin3e283_turn.
Import lin3r_rules lin3e41_tow lin3e38_up lin3e255_tick lin3e258_scale lin3e259_block lin3e223_cycle lin3e221_loop lin3e228_loop lin3e227_relay
 lin3e38_k2 lin3e273_relay lin3e283_scheme lin3e283_test lin3e283_action lin3e283_live.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque rows_at scheduled TInv lin3e228_free.Aligned balanceAt appendRow canPay newFields.
Theorem dated_turn n N l Rt a b w tail e A mode Q top c j :
 let ka:=level n in let ds:=root ka a b w::tail in
 let r:=currentR ka A Q in let larger:=ds++appendRow ds e mode Q in
 2<=A -> TowD larger -> window ka (indexAt A Q) (waitingAt A Q) j ->
 2*pairsAt A (Q+1)<=N -> canPay ds e mode Q r top ->
 DatedInv n N l Rt ds A mode Q top c ->
 2*pairsAt A (Q+1)=2*pairsAt A Q+8 /\
 exists dst, c -[tm]->+ dst /\
 DatedInv n N l Rt larger A mode (Q+1) (newFields ds e mode Q r top) dst.
Proof.
 intros ka ds r larger B D W J C H.
 assert (K:fixedClass (root ka a b w)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 assert (P:pairsAt A (Q+1)=fourMore (pairsAt A Q)) by (unfold pairsAt,fourMore;lia).
 assert (I1:indexAt A (Q+1)=nextEight (indexAt A Q)) by (unfold indexAt,pairsAt,nextEight;lia).
 assert (T1:waitingAt A (Q+1)=twoExtra (waitingAt A Q)) by (unfold waitingAt,twoExtra;lia).
 split;[unfold pairsAt;lia|]. rewrite P in J.
 unfold DatedInv in H. fold ka r in H.
 set (ss:=rows_at ds mode Q r top) in H. destruct H as (X & U).
 destruct (extra_dated _ _ _ _ _ _ _ ds ss e mode Q top _ D X U) as (D0 & V).
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 assert (F:Firstd (root ka a b w) r (rsOf s)) by exact (proj2 (proj1 (proj2 U))).
 destruct (scheduled_action (root ka a b w) tail e mode Q r top s t D0 K (proj1 U) F X C)
    as (out & Y & Z0).
 destruct (base_action n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt
    a b w (tail++appendRow ds e mode Q) s t out c j D Y W J V) as (dst & Path & R).
 exists dst. split;[exact Path|].
 refine (enter_dated n N l Rt a b w (tail++appendRow ds e mode Q) out A mode (Q+1) _ dst D Z0 _).
 rewrite P,I1,T1. exact R.
Qed.
End lin3e283_turn.

Module lin3e284_shelf.
Import lin3e41_tow lin3e41_fin lin3e259_block lin3e221_loop lin3e263_period lin3e264_height lin3e264_layout lin3e281_clock lin3e283_test
 lin3e283_request lin3e270_complete lin3e268_horizon lin3e268_sizes lin3e268_profile lin3e137_cnt lin3e257_measured.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition shelf (d f:ldat) (p:nat->ldat) m := d::f::map p (seq 0 m).
Definition due m b s := request_time (S (S m)) b s.
Definition after_due m b s Q := if due m b s <? Q then S m else m.
Lemma shelf_length d f p m : length (shelf d f p m)=S (S m).
Proof. unfold shelf. cbn [length]. rewrite length_map,length_seq. reflexivity. Qed.
Lemma next_shelf d f p m : shelf d f p (S m)=shelf d f p m++[p m].
Proof.
 unfold shelf. replace (S m) with (m+1) by lia.
 rewrite seq_app,map_app,Nat.add_0_l. reflexivity.
Qed.
Lemma due_capacity m b s :
 S m<=extraCount b (due m b s+1).
Proof.
 unfold extraCount. set (x:=due m b s+1-16*b).
 pose proof (proj1 (proj2 (height_band x))) as L.
 assert (P:0<4^(S (S m))) by (pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia));lia).
 assert (G:4^(S (S m))<=x) by (unfold x,due,request_time,firstTime;lia).
 destruct (le_dec (height x) (S (S m))) as [R|R];[|lia].
 pose proof (Nat.pow_le_mono_r 4 _ _ ltac:(lia) R). lia.
Qed.
Lemma shelf_ok n irr Q A b a j w v x u y m :
 let ka:=level n in
 m<=extraCount b Q -> 2*pairsAt A Q<=cntA (S n) irr ->
 TowD (shelf (lowD ka v) (d3K ka x u y) (higher ka a j w) m).
Proof.
 intros ka L H. apply all_sizes;[unfold ka,level;lia|].
 pose proof (frame_covered (S n) irr A b Q H (windows_all_levels (S n))) as D.
 replace (S n+3) with ka in D by (unfold ka,level;lia).
 intros z U. apply D. lia.
Qed.
Lemma due_step d f p m A b s Q r top :
 let ds:=shelf d f p m in let e:=p m in let z:=delayed A b m s in
 16*b<=Q -> Q<=due m b s -> canPay ds e z Q r top ->
 ds++appendRow ds e z Q=shelf d f p (after_due m b s (Q+1)).
Proof.
 intros ds e z L U C.
 pose proof (exact_request d f (map p (seq 0 m)) e A b s Q r top) as R.
 cbv zeta in R. cbn [length] in R. rewrite length_map,length_seq in R.
 specialize (R L C). change (appendRow ds e z Q=[e] <-> Q=due m b s) in R. unfold after_due.
 destruct (Nat.ltb_spec (due m b s) (Q+1)).
 - rewrite (proj2 R ltac:(lia)),next_shelf. reflexivity.
 - destruct (append_cases ds e z Q) as [E|E];[rewrite E,app_nil_r;reflexivity|].
   apply R in E. lia.
Qed.
End lin3e284_shelf.

Module lin3e366_train.
Import Individual62 lin3e82_word lin3e17_val lin3e38_lvk lin3e51_sweepv lin3e203_ret lin3e216_room lin3e213_train lin3e107_sweep lin3e233_mark
 lin3e233_train lin3e233_middle lin3e233_word lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition sizeD q p := 3+z3 q p.
Definition chargeD q p := 32*z3 q p+72.
Definition valueD p I := (64*train3 p I+152)%Z.
Theorem crossD q p I : scales3 q p -> lin3e233_middle.middle q I ->
 let z:=sizeD q p in let b:=chargeD q p in
 (Z.of_nat b+12*Z.of_nat z<=valueD p I /\ valueD p I<=p4 (S z) /\
   Z.of_nat b<=power z)%Z /\
 vobjX (firstOdd q I) (OT (dtsN (S (S p))) (N.of_nat b)) =
 Some (KV,[0],z,(valueD p I-Z.of_nat b)%Z).
Proof.
 intros S1 M z b.
 destruct (train3_range _ _ _ S1 M) as (R & L & U).
 assert (J:5<=z3 q p) by (unfold z3;destruct S1;lia).
 pose proof (lin3e38_lvk.p4_lin (z3 q p) J) as T.
 rewrite <-p4_eq in T.
 assert (Y:p4 (S z)=(256*p4 (z3 q p))%Z).
 { unfold z,sizeD. change (p4 (S (S (S (S (z3 q p)))))=(256*p4 (z3 q p))%Z).
   rewrite !fourS. ring. }
 pose proof (compare_p4 (S z) (z+3) ltac:(lia)) as A. rewrite (p4_eq (z+3)) in A.
 split.
 - unfold power,valueD,b,chargeD,z,sizeD in *. lia.
 - cbn [vobjX vobj]. rewrite (sweep3 _ _ _ S1 M).
   unfold firstOdd,vend,lval. rewrite R,nat_N_Z.
   change (hv [0]) with 0%Z. cbn [Nat.even]. change (Z.of_nat 2) with 2%Z.
   unfold b,chargeD. repeat match goal with |- context[(?x <=? ?y)%Z] =>
     rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end. reflexivity.
Qed.
End lin3e366_train.

Module lin3e366_join.
Import Individual62 lin3r_round lin3d25_train lin3w_wipe lin3e35_kap lin3e51_wake lin3e50_btrain lin3e203_ret lin3e209_supply lin3e216_room lin3e9_inv
 lin3e115_entry lin3e360_open lin3e359_return lin3e359_end lin3e233_mark lin3e233_train lin3e222_child lin3e222_guard lin3e366_train lin3e365_merge
 lin3e220_merge lin3e359_scale lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition spanD ka:= next_size (P0K ka)-2.
Definition depthD ka:=sizeD (above ka) (spanD ka).
Lemma scalesD ka : scales3 (above ka) (spanD ka).
Proof. unfold scales3,above,childWidth,PK,spanD,next_size,end_size,tsize,P0K. lia. Qed.
Lemma shapeD m R h : suffix12 m R h =
 trainR (dts (S (S (spanD (S m+2))))) (Db *> [S0]^^h *> R).
Proof.
 unfold suffix12,trainE. replace (next_size (P0K (S m+2))-1) with
 (S (spanD (S m+2))) by (unfold spanD,next_size;lia). reflexivity.
Qed.
Lemma depth_formula ka : 5*depthD ka=13*next_size (P0K ka)+20.
Proof. unfold depthD,sizeD,z3,above,childWidth,spanD,next_size,end_size,tsize,PK. lia. Qed.
Local Opaque power lin3e93_sweep.p4.
End lin3e366_join.

Module lin3e373_return.
Import lin3b2_rle lin3c3_marker lin3e203_ret lin3e230_fire lin3e366_train.
Local Open Scope nat_scope.
Definition jumpSize ka e:=sizeD (third ka) (e-2).
End lin3e373_return.

Module lin3e525_tick.
Import lin3e19_cert lin3e20_zone lin3e27_law lin3e30_carry lin3e34_tr lin3e503_direct lin3e525_pass lin3e525_raw lin3e41_tow lin3e41_cyc lin3e257_div
 lin3e257_gate lin3e227_upper lin3e230_cost lin3e30_e2c lin3e35_cst lin3e36_deb.
Local Open Scope Z_scope.
Definition lastPaid P r rs := last (newL P r rs) 0.
Definition budgeted d r rs :=
 LvD d /\ (4<=dP d)%nat /\
 tested (dcl d) (dP d) (dlo d) (dM d) r rs.
Definition sixGap P := (6*lin3e0_fastphi.LpF P)%N.
Definition readyGap d s := lin3e34_tr.GI (dP d) (dM d) s.
Definition further P x g gf := thirdGap P gf-bill P x g/15.
Definition afterCarry P r rs g : lst :=
 (removelast (newL P r rs),(Z.to_N (token P (lastPaid P r rs) g)-2)%N,None,None).
Inductive Rise : nat -> Z -> list lev -> list lev -> Prop :=
| RiseTop P r :
   (1<=P)%nat -> 0<=r -> 0<=r-tollL P ->
   Rise P r [] [([sixGap P],Some (Z.to_N (r-tollL P)),None)]
| RisePlace d r rs G b z :
   budgeted d r rs -> readyGap d (rs,G,None,b) ->
   Rise (dP d) r (lvOf (dP d) (rs,G,None,b)::z)
     (lvOf (dP d) (plS (dP d) r rs G b)::z)
| RiseMerge d r rs g z :
   budgeted d r rs -> readyGap d (rs,sixGap (dP d),Some g,None) ->
   merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) ->
   Rise (dP d) r (lvOf (dP d) (rs,sixGap (dP d),Some g,None)::z)
     (lvOf (dP d) (mgS (dP d) r rs g)::z)
| RiseCarry d r rs g gf z z' :
   budgeted d r rs -> readyGap d (rs,sixGap (dP d),Some g,Some gf) ->
   merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) ->
   enough d (lastPaid (dP d) r rs) g gf ->
   Rise (Pnx (dP d)) (further (dP d) (lastPaid (dP d) r rs) g gf) z z' ->
   Rise (dP d) r (lvOf (dP d) (rs,sixGap (dP d),Some g,Some gf)::z)
     (lvOf (dP d) (afterCarry (dP d) r rs g)::z').
Theorem rise_sound P r z z' : Rise P r z z' ->
 forall X, AscV P X r z (Z.to_N X) z'.
Proof.
 intro T. induction T as [P r H R U|d r rs G b z [D [K L]] B|
    d r rs g z [D [K L]] B F|d r rs g gf z z' [D [K L]] B F J T IH];intro X.
 - exact (ascV_nil P X r H U R).
 - exact (proj1 (var_place (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D K X r rs G b z B L)).
 - exact (proj1 (var_merge (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D K X r rs g z B L F)).
 - set (P:=dP d) in *. set (u:=lastPaid P r rs) in *.
   destruct J as ((Y & W & C) & A & E & R).
   assert (T0:debB (2*P+3)=true) by (apply debB_all;lia).
   assert (H0:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
   destruct (exact_fees P u g) as (X1 & X2).
   assert (J:B0of P (dM d)<=Z.of_N (Z.to_N (token P u g)-2)).
   { change (B0of P (dM d)<=token P u g-2) in R. clear - R. lia. }
   exact (proj1 (var_carry (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D K X r rs g gf z
      (dkc d) (djc d) (dkk d) (Z.to_N (token P u g)) z' B L T0
      F Y W C A H0 _ _ X1 X2 (IH (token P u g)) J)).
Qed.
End lin3e525_tick.

Module lin3e374_dates.
Import lin3r_rules lin3e41_tow lin3e255_tick lin3e273_row lin3e259_block lin3e261_extend lin3e223_cycle lin3e221_loop lin3e228_capacity lin3e228_free
 lin3e228_loop lin3e227_relay lin3e223_place lin3e38_k2 lin3e283_scheme lin3e283_test lin3e137_cnt lin3e369_depth lin3e369_relay lin3e368_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition pairsB irr A Q := pairsAt A Q+2*(1-origin irr).
Definition indexB irr A Q := indexAt A Q+3*(1-origin irr).
Definition waitB irr A Q := waitingAt A Q+(1-origin irr).
Definition remB ka irr A Q := balanceAt ka (indexB irr A Q) (waitB irr A Q).
Local Opaque rows_at scheduled TInv Aligned balanceAt.
End lin3e374_dates.

Module lin3e502_date.
Import Individual62 lin3e9_inv lin3e368_origin lin3e38_k2 lin3e374_dates lin3e259_block lin3e227_relay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition first_date ka := (ka-12)/8.
Lemma correct_date ka Q : first_date ka<=Q <-> ka<=19+8*Q.
Proof.
 unfold first_date. pose proof (Nat.div_mod (ka-12) 8 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (ka-12) 8 ltac:(lia)). lia.
Qed.
Lemma dated_indices Q :
 indexB false 2 Q=12+8*S Q /\ waitB false 2 Q=1+2*S Q.
Proof. unfold indexB,waitB,origin,indexAt,waitingAt,pairsAt. lia. Qed.
End lin3e502_date.

Module lin3e371_tower.
Import lin3e35_kap lin3e20_zone lin3e209_supply lin3e223_place lin3e224_cross lin3e203_ret lin3e371_end lin3e371_drain lin3e366_join lin3e359_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition towerBudget ka d :=
 let z:=depthD ka in
 (power (next_size (P0K ka))+power z+power (throughD ka z)<=d)%Z.
Lemma tower_formula ka : 5*throughD ka (depthD ka)=29*next_size (P0K ka)+45.
Proof.
 pose proof (depth_formula ka). unfold throughD,endHeight,qHigh,upperP,Pnx,PK,next_size,end_size,tsize in *. lia.
Qed.
Local Opaque power lin3e93_sweep.p4 lin3e137_cnt.cntA P0K PK depthD.
End lin3e371_tower.

Module lin3e368_regular.
Import lin3e213_train lin3e35_kap lin3e36_res lin3e36_resK lin3e115_entry lin3e220_front lin3e221_blocks lin3e203_ret lin3e366_join lin3e362_gate
 lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition regularBudget ka d :=
 (power (next_size (P0K ka))+2*power (depthD ka)<=d)%Z.
Lemma budget_start ka d : regularBudget ka d ->
 (0<=d /\ power (next_size (P0K ka))<=d)%Z.
Proof.
 unfold regularBudget,power. rewrite <-!p4_eq.
 pose proof (four_pos (next_size (P0K ka)+3)).
 pose proof (four_pos (depthD ka+3)). lia.
Qed.
End lin3e368_regular.

Module lin3e472_room.
Import lin3e84_seq lin3e35_kap lin3e206_toll lin3e472_cost lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma six_level : Z.of_nat (P0K 6)=31399.
Proof. unfold P0K. rewrite N_nat_Z. vm_compute. reflexivity. Qed.
Lemma seven_level : Z.of_nat (P0K 7)=125607.
Proof. unfold P0K. rewrite N_nat_Z. vm_compute. reflexivity. Qed.
End lin3e472_room.

Module lin3e473_tower.
Import lin3r_rules lin3e35_kap lin3e36_res lin3e36_resK lin3e216_room lin3e83_law lin3e221_loop lin3e221_next lin3e203_ret lin3e368_origin
 lin3e224_class lin3e224_margin lin3e228_loop lin3e25_body lin3e371_drain lin3e366_join lin3e359_end lin3e359_scale lin3e96_ind lin3e371_tower
 lin3e472_room lin3e358_entry lin3e368_regular lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma enough_depth ka m : throughD ka (depthD ka)+3<=m ->
 regularBudget ka (3*p4 m) /\ towerBudget ka (3*p4 m).
Proof.
 intro H. pose proof (tower_formula ka). pose proof (lin3e366_join.depth_formula ka).
 unfold regularBudget,towerBudget,power. rewrite <-!p4_eq.
 pose proof (compare_p4 (next_size (P0K ka)+3) m ltac:(lia)).
 pose proof (compare_p4 (depthD ka+3) m ltac:(lia)).
 pose proof (compare_p4 (throughD ka (depthD ka)+3) m H). split;lia.
Qed.
Local Opaque p4 depthD throughD PK P0K.
End lin3e473_tower.

Module lin3e367_join.
Import lin3e212_short lin3e115_entry lin3e216_room lin3e137_cnt lin3e223_place lin3e366_join lin3e366_train lin3e233_train lin3e213_train
 lin3e360_open lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma return_room ka y : (p4 (S (depthD ka))<=Z.of_nat y)%Z ->
 (3*p4 (upperP ka)<=Z.of_N (N.of_nat y))%Z.
Proof.
 intro H. pose proof (compare_p4 (upperP ka) (depthD ka)
   ltac:(unfold depthD,sizeD,z3;rewrite upperSize;lia)) as A.
 pose proof (four_pos (upperP ka)). rewrite fourS in H. lia.
Qed.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4.
End lin3e367_join.

Module lin3e490_post.
Import Individual62 lin3r_round lin3w_wipe lin3e9_inv lin3e360_open lin3e366_join lin3e486_cross lin3e203_ret.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition post_saved m Fb R y f :=
 let ka:=S m+2 in
 lin3w_wipe.CHr (ls (from_index m Fb 12) (btoks (kept_at ka 10))) [2;y] [Tp] (end_train (depthD ka) f R).
End lin3e490_post.

Module lin3e366_drop.
Import Individual62 lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3w_wipe lin3e107_cfold lin3e136_gap lin3e51_wake lin3e50_btrain lin3e82_tok
 lin3e51_sweepv lin3e136_dv lin3e203_ret lin3e216_room lin3e213_train lin3e233_mark lin3e233_train lin3e233_middle lin3e233_word lin3e366_train
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition billD q V := (V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8)%Z.
Definition nextD q V h := Z.to_nat (Z.of_nat h-billD q V).
Definition returnD q p I B :=
 (Z.of_nat (B+trainMass (S (S p))+14)+valueD p I+
  p4 (S (sizeD q p))-4*Z.of_nat (sizeD q p)+1)%Z.
Theorem train_return q p I X N h : scales3 q p -> lin3e233_middle.middle q I ->
 Rep (firstOdd q I) X N ->
 let z:=sizeD q p in let V:=valueD p I in
 (2*power z<=Z.of_nat h)%Z ->
 (0<=billD z V<=power z /\ Z.of_nat (nextD z V h)=Z.of_nat h-billD z V)%Z /\
 forall l j r, exists y,
 (p4 (S z)<=Z.of_nat y /\ Z.of_nat y=returnD q p I (j+cl K1 [0] X+N.to_nat N)%nat)%Z /\
 cfgS (firstOdd q I) X l j ([S0]^^(N.to_nat N) *>
    trainR (dts (S (S p))) (Db *> [S0]^^h *> r)) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (end_train z (nextD z V h) r).
Proof.
 intros H M R z V U. destruct (crossD _ _ _ H M) as ((L & A & C) & Step).
 set (b:=chargeD q p) in *. fold z V in L,A,C,Step.
 assert (Z0:10<=z) by (unfold z,sizeD,z3;destruct H;lia).
 assert (Cost:(0<=billD z V<=power z)%Z).
 { pose proof (p4_Lp (z-1)) as T. replace (S (z-1)) with z in T by lia.
   unfold billD,power. rewrite <-p4_eq. replace (z+3) with (S (S (S z))) by lia.
   rewrite !fourS. rewrite fourS in A. lia. }
 split;[unfold nextD;lia|]. intros l j r.
 destruct (vobjXC_ok _ _ _ Step X N R l j ([S0]^^(h-b) *> r))
    as (W & G & n & P & Run & Len).
 cbn [objsV] in Run. rewrite !Nat2N.id,dts_dtsN in Run.
 cbn [olen1 clS firstOdd] in Len. rewrite Nat2N.id in Len.
 assert (D:Rep (KV,[0],z,(V-Z.of_nat h)%Z) W (N.of_nat (N.to_nat G+(h-b)))).
 { destruct P as (E & F & T & B). split;[exact E|]. split;[exact F|]. split;[exact T|]. lia. }
 assert (D0:(p4 (S z)<=power z)%Z) by
   (unfold power;rewrite <-p4_eq;apply compare_p4;lia).
 destruct (death_V 0 z _ W _ ltac:(lia) D ltac:(lia) ltac:(lia)
   ltac:(unfold gdead,billD in *;lia) l n r) as (y & Path & Y).
 exists y. split.
 - unfold returnD,trainMass. fold z V. lia.
 - rewrite Nat2N.id,zsplit in Path. unfold end_train,nextD,billD. unfold gdead in Path.
   replace (Z.of_nat h-(V+p4 (S z)+8*Z.of_nat (Lp (z-1))+8))%Z with
   (-(V-Z.of_nat h)-p4 (S z)-8*Z.of_nat (Lp (z-1))-8)%Z by ring.
   replace h with (b+(h-b)) at 1 by lia. rewrite zsplit. eapply evstep_trans;[exact Run|exact Path].
Qed.
End lin3e366_drop.

Module lin3e370_limit.
Import Individual62 lin3e107_cfold lin3e216_room lin3e213_train lin3e233_mark lin3e233_train lin3e366_train lin3e366_drop lin3e233_middle lin3e38_lvk
 lin3e239_cells lin3e233_word lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma return_limit q p I W h j :
 scales3 q p -> lin3e233_middle.middle q I ->
 Rep (firstOdd q I) W (N.of_nat h) ->
 (h<=3)%nat -> Z.of_nat j<=12*p4 q ->
 returnD q p I (j+cl K1 [0%nat] W+h)%nat<=120*p4 (sizeD q p).
Proof.
 intros A M Q H J.
 pose proof (object_bound q p I W h 0 A Q) as E.
 destruct (crossD _ _ _ A M) as ((_ & B & _) & _).
 set (z:=sizeD q p) in *. destruct A as (L & T).
 pose proof (lin3e213_train.mass_formula (S (S p))) as F.
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (compare_p4 q z ltac:(unfold z,sizeD,z3;lia)).
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as U. rewrite <-p4_eq in U.
 unfold returnD. fold z. rewrite fourS in B |- *.
 cbn [clS firstOdd] in E. lia.
Qed.
End lin3e370_limit.

Module lin3e370_mass.
Import Individual62 lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e17_law lin3e190_merge lin3e216_room lin3e213_train lin3e20_zone
 lin3e115_entry lin3e92_inv lin3e222_child lin3e222_guard lin3e220_merge lin3e213_pair lin3e104_cst lin3e38_lvk lin3e365_tight lin3e239_cells
 lin3e39_sz lin3e222_values lin3e220_front lin3e220_choice lin3e16_child lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cancel_large a r o e w :
 ((a+1)*r+o-3-(a*r+e)+(w-4)) = r+(o-e)+w-7.
Proof. ring. Qed.
End lin3e370_mass.

Module lin3e491_mass.
Import Individual62 lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e17_law lin3e190_merge lin3e216_room lin3e213_train lin3e20_zone
 lin3e115_entry lin3e92_inv lin3e222_child lin3e222_guard lin3e220_merge lin3e213_pair lin3e104_cst lin3e38_lvk lin3e365_tight lin3e239_cells
 lin3e39_sz lin3e222_values lin3e220_choice lin3e16_child lin3e370_mass lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma ascent_band ka i w s n G : (3<=ka)%nat ->
 bandR ka i 3=true -> 0<=signedM ka i 3 w ->
 childNumbers ka i 3 w s n -> Z.of_N G<=p4 (above ka) ->
 Z.of_nat (mass (FO (above ka) t1) s (N.to_nat n) (N.to_nat G))<=12*p4 (above ka).
Proof.
 intros H R D (_ & _ & M) B.
 unfold bandR in R. apply Z.leb_le in R.
 set (p:=PK ka) in *.
 assert (K:(5<=p)%nat) by (unfold p,PK;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 pose proof (tight_ceiling p (szPL ka 0 H) (remT ka i 3) K ltac:(lia)) as U.
 change (4*billM ka i 3<5*4^Z.of_nat (sizeM ka)) in U.
 unfold signedM in D. rewrite <-p4_eq in U,R.
 pose proof (OGPE_R p (proj1 (szPL ka 0 H))) as E.
 pose proof (lin3e17_law.LpN_Z p) as L. rewrite <-p4_eq,fourS in L.
 pose proof (compare_p4 p (above ka) ltac:(unfold above,childWidth,p;lia)).
 pose proof (compare_p4 (sizeM ka) (above ka) ltac:(unfold above,childWidth,sizeM,PEof;lia)).
 pose proof (compare_p4 (childWidth ka+2) (above ka) ltac:(unfold above;lia)) as F.
 rewrite p4_eq in F at 1. fold (FF (childWidth ka)) in F.
 pose proof (lin3e38_lvk.p4_lin (above ka) ltac:(unfold above,childWidth;lia)) as V. rewrite <-p4_eq in V.
 assert (P:(childWidth ka<=above ka)%nat) by (unfold above;lia).
 unfold childMass3,gainM,psiIn in M. fold p in M.
 rewrite cancel_large,E in M.
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. rewrite lin3e16_child.cellsFN_O in M.
 assert (T:(p<=above ka)%nat) by (unfold above,childWidth,p;lia).
 pose proof (compare_p4 (S p) (above ka) ltac:(unfold above,childWidth,p;lia)) as Q. rewrite fourS in Q. lia.
Qed.
End lin3e491_mass.

Module lin3e504_shape.
Import lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e227_relay lin3e228_loop lin3e368_origin lin3e502_date lin3e36_res lin3e224_class lin3e224_margin
 lin3e221_next lin3e92_crossz.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.c2K lin3e38_k2.kap2K.
Lemma date_gates n Q :
 let ka:=level n in 20<=ka -> 2*Q<=ka+2 -> first_date ka<=Q ->
 let i:=20+8*Q in let t:=3+2*Q in
 i0K ka+4<=firstIndex false (18+4*Q) /\ 2*(18+4*Q)<=cntA (S n) false /\
 relayIndex false (18+4*Q) i /\ gates ka i t /\ gates ka (nextEight i) (twoExtra t).
Proof.
 intros ka K H D i t. apply correct_date in D.
 assert (B:window ka i t 5).
 { pose proof (pK_big ka ltac:(lia)). unfold window,largeExp,margin,smallIndex,i,t. lia. }
 pose proof (window_checks ka i t 5 ltac:(lia) B) as C.
 split;[unfold firstIndex,lin3e368_origin.origin,i0K;pose proof (Nat.Div0.mul_div_le ka 2);lia|].
 split;[pose proof (kL_ge (S n));unfold cntA;unfold ka,level in *;destruct (Nat.even (S n));lia|].
 split;[unfold relayIndex,firstIndex,lin3e368_origin.origin,i;lia|].
 split.
 - pose proof (proj1 (C 0 ltac:(lia))) as A. rewrite !Nat.add_0_r in A. exact A.
 - replace (twoExtra t) with (t+2*1) by (unfold twoExtra;lia). exact (proj1 (C 1 ltac:(lia))).
Qed.
End lin3e504_shape.

Module lin3e526_scan.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e11_inv lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge lin3e34_tr lin3e503_direct
 lin3e41_tow lin3e257_gate lin3e525_tick lin3e525_core lin3e525_pass lin3e276_trail.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K OGc PEc lin3e16_child.FF psi lin3e27_law.CD lin3e227_relay.balanceAt lin3e230_cost.thirdGap
 lin3e257_div.token lin3e257_div.bill outR lin3e229_hit.hitValue KR.
Definition scanned d r rs := budgeted d r rs /\
 merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) /\
 lastPaid (dP d) r rs=outR d r (length rs).
Lemma scan_labels d r rs s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in
 let x:=last (newL P r rs) 0 in let E:=(2*S P+2)%nat in
 scanned d r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b h /\
 mergeB (S P) a b h (dtsN P)=Some (E,rho,m) /\
 left_labels P rs r s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true.
Proof.
 intros P L x E ((D & K4 & Paid) & M & _) S0 R.
 destruct D as (HP & _ & Cl & LO & _ & Gap & HD & _ & B & D0 & DM & _ & _ & _ & J).
 destruct (tested_cross _ _ _ _ _ _ L K4 LO Gap Paid J) as (V & Q & X & Z0 & _).
 unfold lastPaid in M. fold P in Q,X,M,Z0,V,D0,DM,HP,B. fold x in X,M,Z0.
 assert (Band:0<=dD0 d+4*x<=4^Z.of_nat P) by (clear - LO D0 DM Z0;lia).
 rewrite <-R in V.
 pose proof (pattern_merge (dcl d) Cl P K4 (KR P) (dD0 d) eq_refl HD B (gapsOf P rs) s n G S0 V) as U.
 cbv zeta in U. rewrite R,Q,X in U.
 destruct (U Band M) as (Bs & a & b & rho & m & Y & O & I0 & A & Z1).
 exists Bs,a,b. eexists. exists rho,m.
 exact (conj Y (conj O (conj Z1 (conj I0 A)))).
Qed.
End lin3e526_scan.

Module lin3e526_child.
Import lin3e41_tow lin3e257_gate lin3e229_hit lin3e230_enter lin3e237_value lin3e525_tick lin3e276_trail lin3e276_value lin3e276_enter lin3e273_local
 lin3e526_scan lin3e273_merge lin3e35_cst lin3e30_e2c lin3e230_cost lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e17_valb
 lin3e20_asc lin3e20_zone lin3e27_law lin3e34_tr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi CD lin3e227_relay.balanceAt outR
 lin3e257_div.token lin3e257_div.bill KR thirdGap hitValue price3.
Definition charged d r rs G g gf := scanned d r rs /\
 readyGap d (rs,G,Some g,Some gf) /\
 lin3e273_local.landing d (outR d r (length rs)) g /\ 0<=thirdGap (dP d) gf.
Theorem scan_child d r rs G g gf s n Y :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 charged d r rs G g gf ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m, left_labels P rs r s n Bs /\ ge2 Bs /\
 measured_child P x g u m /\
 forall l Rt, upAt P l s n Y (denZ P [lvOf P row] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros row P x (Scan & (HG & Hg) & (L & V & W) & U) S0 R.
 pose proof Scan as ((D & _) & _ & E).
 change (G=(6*lin3e0_fastphi.LpF P)%N) in HG. subst G.
 destruct (scan_labels d r rs s n Y Scan S0 R)
   as (Bs & a & b & h & rho & m & X & M & Z0 & O & Q).
 assert (HP:(2<=P)%nat) by exact (proj1 D).
 change (last (newL P r rs) 0=x) in E. fold P in M,O,Q. rewrite E in O,Q.
 destruct (mergeB_ok _ _ _ _ _ _ _ _ 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 assert (J:(2*S P+2)%nat=S (pc3 P)) by (unfold pc3;lia).
 destruct (gate_sound (pc3 P) _ rho (g-4)%N (hitValue P x (Z.of_N g))
    (dkc d) (djc d) (dkk d) J ltac:(unfold pc3;lia) I ltac:(clear - Hg;lia)
    ltac:(rewrite Q,N2Z.inj_sub by lia;reflexivity) L V W)
    as (ct & u & inc & HC & T).
 assert (Z1:(2*pc3 P+3)%nat=S (Pnx P)) by (unfold pc3,Pnx;lia).
 rewrite Z1 in HC,T. rewrite J in M.
 assert (HU:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 exists Bs,u,(inc+m)%N.
 refine (conj Z0 (conj (proj1 X) (conj (conj T (child_account P x g rho m ct u inc Hg O Q HC T)) _))).
 exact (enter_child P s n Y _ g gf Bs a b h rho m ct u inc
    ltac:(clear - HP;lia) X M Hg HC U HU).
Qed.
End lin3e526_child.

Module lin3e394_cross.
Import Individual62 lin3r_rules lin3d25_train lin3e107_cfold lin3e51_wake lin3e50_btrain lin3e82_tok lin3e51_sweepv lin3e213_train lin3e233_mark
 lin3e233_middle lin3e233_word lin3e366_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition before_drop q p I j l h r dst :=
 let z:=sizeD q p in let V:=valueD p I in
 exists W n g, Rep (KV,[0],z,(V-Z.of_nat h)%Z) W (N.of_nat g) /\
 dst=cfgK KV [0] W l n ([S0]^^g *> r) /\
 h-chargeD q p<=g /\
 (Z.of_nat (chargeD q p)+12*Z.of_nat z<=V<=p4 (S z))%Z /\
 (Z.of_nat n+Z.of_nat (cl KV [0%nat] W)+Z.of_nat g=
  Z.of_nat (j+trainMass (S (S p))+14)+Z.of_nat h)%Z.
Theorem cross_only q p I X N h :
 scales3 q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) X N ->
 chargeD q p<=h ->
 forall l j r, exists dst,
 cfgS (firstOdd q I) X l j ([S0]^^(N.to_nat N) *>
    trainR (dts (S (S p))) (Db *> [S0]^^h *> r)) -[tm]->* dst /\
 before_drop q p I (j+cl K1 [0] X+N.to_nat N) l h r dst.
Proof.
 intros H M R U l j r. destruct (crossD _ _ _ H M) as ((L & A & C) & Step).
 set (b:=chargeD q p) in *. set (z:=sizeD q p) in *. set (V:=valueD p I) in *.
 destruct (vobjXC_ok _ _ _ Step X N R l j ([S0]^^(h-b) *> r))
    as (W & G & n & P & Run & Len).
 cbn [objsV] in Run. rewrite !Nat2N.id,dts_dtsN in Run.
 cbn [olen1 clS firstOdd] in Len. rewrite Nat2N.id in Len.
 assert (D:Rep (KV,[0],z,(V-Z.of_nat h)%Z) W (N.of_nat (N.to_nat G+(h-b)))).
 { destruct P as (E & F & T & B). split;[exact E|]. split;[exact F|]. split;[exact T|]. lia. }
 eexists. split.
 - replace h with (b+(h-b)) at 1 by lia. rewrite zsplit. exact Run.
 - exists W,n,(N.to_nat G+(h-b)). split;[exact D|]. split;[rewrite zsplit;reflexivity|].
   split;[lia|]. split;[exact (conj L A)|]. unfold trainMass. lia.
Qed.
End lin3e394_cross.

Module lin3e506_start.
Import lin3e257_budget lin3e366_join lin3e371_drain lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Definition initialFields j : fields := (0,N.of_nat (j-2),None,None).
Definition reserve ka j :=
 let e:=throughD ka (depthD ka) in
 (p4 (S e)<=Z.of_nat j<=16*p4 e)%Z.
End lin3e506_start.

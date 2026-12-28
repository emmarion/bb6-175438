(* 40 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e112_to_e216_room e126_to_e133_vlife
 e126_to_e402_gate e131_to_f79_base e133_to_e240_wake e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size
 e206_to_e482_bill e206_to_e618_low e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e22_to_e57_ev e237_to_xx0_contact
 e25_to_e67_next e27_to_e38_up e37_to_e127_toti e38_to_e38_fin e39_to_w48_pow e50_to_e87_run e51_to_e107_sweep e51_to_z07_low e52_to_e52_e2 e54_to_e90_res
 e56_to_e84_odd e63_to_e72_lev e74_to_e91_irr e74_to_e96_ind e77_to_e98_inst e93_to_e191_boundary e98_frz0_to_wake e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e280_gap.
Import lin3e276_enter lin3e41_tow lin3b2_rle lin3e11_inv lin3e257_gate lin3e257_budget lin3e276_trail lin3e9_inv lin3e20_zone lin3e30_lv2 lin3e34_tr
 lin3e9_ret lin3e223_place lin3e261_pay.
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
 destruct (newGs_labels _ _ _ a _ E) as [A B].
 rewrite gapsR_new,A,B,N2Z.id.
 change ([S0]^^(N.to_nat (bigToken u x-2)) *> trailR (gapsOf P ys++[(a-2)%N]) (den Rt 0inf)=
    [S0]^^(N.to_nat (bigToken u x-2)) *> denZ P [(gapsOf P ys++[(a-2)%N],None,None)] Rt).
 rewrite denZ_cons. reflexivity.
Qed.
Definition coin d r s := Z.to_N (payment d r (brief s)).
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
Import lin3e257_budget lin3e41_tow lin3e34_tr lin3e280_gap lin3e258_forecast lin3e38_up.
Local Open Scope nat_scope.
Definition empty_row d r st a : lst :=
 (removelast (newL (dP d) r (rsOf st)),(a-2)%N,None,None).
Fixpoint cleared ds ss r a {struct ds} : list lst :=
 match ds,ss with
 | d::t,s::u=>
   let tag:=match t with []=>a | _::_=>coin d r s end in
   empty_row d r s tag::cleared t u (forecast d r (brief s)) a
 | _,_=>[]
 end.
End lin3e281_clear.

Module lin3e246_phase.
Import lin3e233_middle lin3e213_contact lin3e233_word lin3r_rules lin3t_round lin3b1_jump lin3e190_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition stoppedOdd q r dst l s m G :=
 lin3e233_middle.middle q (atOdd q s G) /\
 holding (firstOdd q (atOdd q s G)) (mass (FO q t1) s (N.to_nat m) (N.to_nat G)) l r dst.
End lin3e246_phase.

Module lin3e240_size.
Import lin3e38_lvk lin3e98_frz0 lin3e136_gap lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma rear_cost p : 10<=p ->
 (Z.of_nat (Nfz p)<=16*p4 p)%Z.
Proof.
 intro P. pose proof (frz_room0 p).
 pose proof (p4_Lp p) as L. rewrite fourS in L.
 pose proof (p4_lin p ltac:(lia)) as R. rewrite <-p4_eq in R. lia.
Qed.
End lin3e240_size.

Module lin3e242_limit.
Import lin3e38_lvk lin3e98_frz0 lin3e136_gap lin3e213_train lin3e216_room lin3e240_guard lin3e214_end lin3e240_finish lin3e240_size lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ending4 q p I := (16*trainValue4 q p I+16)%Z.
Definition finalSize q p := 2+(p+q).
Local Open Scope Z_scope.
Lemma ending_ready q p I : scales4 q p -> plain_ready q p I ->
 let e:=finalSize q p in
 12*Z.of_nat e<=ending4 q p I /\ ending4 q p I<=5*p4 e.
Proof.
 intros S0a M e.
 destruct (plain_bounds q p I S0a M) as (_ & L & U).
 pose proof (scale_square (p+q) ltac:(destruct S0a;lia)).
 assert (E:p4 e=16*p4 (p+q)).
 { change (p4 (S (S (p+q)))=16*p4 (p+q)). rewrite !fourS. lia. }
 assert (T:Z.of_nat e=Z.of_nat (p+q)+2) by (unfold e,finalSize;lia).
 unfold ending4. nia.
Qed.
Lemma far4 q p I g :
 let e:=finalSize q p in let V:=ending4 q p I-Z.of_nat (g-Nfz p) in
 scales4 q p -> plain_ready q p I -> 32*p4 e<=Z.of_nat g ->
 (Nfz p<=g /\ 12*e<=g-Nfz p)%nat /\ 16*p4 e<=gdead e V.
Proof.
 intros e V H M G.
 pose proof (proj2 (ending_ready _ _ _ H M)) as U. fold e in U.
 pose proof (rear_cost p (proj1 H)) as K.
 pose proof (compare_p4 (S (S p)) e ltac:(unfold e,finalSize;lia)) as B. rewrite !fourS in B.
 pose proof (p4_lin e ltac:(unfold e,finalSize;destruct H;lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp (e-1)) as P. replace (S (e-1)) with e in P by (unfold e,finalSize;lia).
 assert (Q:(5<=e)%nat) by (unfold e,finalSize;destruct H;lia).
 unfold gdead,V. rewrite fourS. lia.
Qed.
Lemma ending_bounds q p I : scales4 q p -> within4 q I ->
 let e:=finalSize q p in
 12*Z.of_nat e<=ending4 q p I /\ ending4 q p I<=5*p4 e.
Proof. intros H M. exact (ending_ready _ _ _ H (ready4 _ _ _ H M)). Qed.
End lin3e242_limit.

Module lin3e242_fall.
Import lin3r_rules lin3r_round lin3k_phi lin3e38_lvk lin3e82_word lin3e98_frz0 lin3e107_cfold lin3e136_gap lin3e213_train lin3e213_contact
 lin3e240_guard lin3e240_finish lin3e240_pass lin3e136_d1 lin3e197_span lin3e242_limit lin3e82_tok lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition credit4 q p D B :=
 let e:=finalSize q p in
 (Z.of_nat (B+length (fzBL p (Nfz p)))+ending4 q p (value q D)
   +p4 (S e)-4*Z.of_nat e-4)%Z.
Definition rest4 q p D g :=
 gdead (finalSize q p) (ending4 q p (value q D)-Z.of_nat (g-Nfz p)).
Definition exit4 e l y b r :=
 lin3w_wipe.CHr l [2;y] [Tp] (lin3e197_span.behind e b r).
Lemma finish4 q p D B g l tail c :
 let e:=finalSize q p in let I:=value q D in
 scales4 q p -> plain_ready q p I -> (32*p4 e<=Z.of_nat g)%Z ->
 left4 q p D B l ([S0]^^(g-Nfz p) *> tail) c ->
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 c -[tm]->+ exit4 e l y b tail.
Proof.
 intros e I H M G (W & V & m & R & A & ->).
 destruct (far4 _ _ _ _ H M G) as ((_ & Gap) & Paid).
 pose proof (proj1 (ending_ready _ _ _ H M)) as F.
 fold e in Gap,Paid,F.
 set (x:=N.to_nat V+(g-Nfz p)).
 set (J:=(ending4 q p I-Z.of_nat (g-Nfz p))%Z).
 assert (Q:5<=e) by (unfold e,finalSize;destruct H;lia).
 assert (T:Rep (K1,[0],e,J) W (N.of_nat x)).
 { destruct R as (X & L & B0 & U).
   split;[exact X|]. split;[exact L|]. split;[reflexivity|].
   change (Eh [0%nat] W=(16*trainValue4 q p I+16-Z.of_nat 0+Z.of_N V)%Z) in U.
   unfold J,x,ending4. lia. }
 pose proof (p4_lin e Q) as P. rewrite <-p4_eq in P.
 fold J in Paid.
 destruct (death_1 0 e J W (N.of_nat x) ltac:(lia) T
   ltac:(unfold J,x;lia) ltac:(unfold x;lia) ltac:(lia) l m tail) as (y & Run & Y).
 exists y,(Z.to_nat (gdead e J)).
 split.
 - change (m+cl K1 [0] W+N.to_nat V=B+length (fzBL p (Nfz p))) in A.
   unfold credit4. fold e I. unfold J,x in Y. rewrite fourS in Y |- *. lia.
 - split.
   + unfold rest4. fold e I J. lia.
   + rewrite Nat2N.id in Run. unfold x in Run. rewrite zsplit in Run.
     replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in Run by lia. exact Run.
Qed.
End lin3e242_fall.

Module lin3e292_odd.
(* At an odd residue K1 consumes the whole width. *)
Import lin3r_rules lin3k_phi lin3e82_word lin3e93_frz lin3e107_cfold lin3e233_word lin3e233_middle lin3e292_room lin3e292_space lin3e292_choose lin3e292_train
 lin3e240_wake lin3e93_sweep lin3r_round lin3zg_touch.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem dies_odd q p I Y far beh Mo Mb : Dies Y far beh (6*Lp (S p)) -> (forall r,[S1]^^7 *> rs (T1::Y) (far r)=Mo *> r) -> (forall r,beh r=Mb *> r) ->
 separation q p -> lin3e233_middle.middle q I -> Nat.even (bres I)=false ->
 before_word (firstOdd q I) (fun r=>[S1]^^7 *> rs (T1::Y) (far r)) (length Mo)
             beh (length Mb) (lane true (S q) (creditAt true q p I)).
Proof.
 intros WK EO EB A M C.
 destruct (fuel_bounds _ _ _ A M) as (_ & V & _ & B & J).
 refine (land_step K1 [0] q I K1 (6*Lp (S p)-6) _ _ _ _ _ EO EB _).
 intro T. unfold LandsAll. destruct (bres_spec I) as (_ & _ & Lim).
 assert (O:exists c,c<=1 /\ bres I=1+2*c)
   by (destruct (bres I) as [|[|[|[|i]]]];cbn in C;try discriminate;[exists 0|exists 1|];lia).
 destruct O as (c & Hc & C0). rewrite C0.
 unfold lval. change (hv [0]) with 0%Z. split;[lia|].
 intros X Ne L E H. unfold light in *. rewrite p4_eq in B. subst q.
 change (mf (length X)) with (mE 1 (length X)) in *.
 destruct (touch1_hd c Y far beh _ Hc WK 0 X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
  as (Z & m & k & _ok & Id & Len & Eq & Cost & Run).
 exists (@nil nat),Z,m,k. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
 split;[reflexivity|]. split;[lia|]. split;[|exact Run].
 unfold lane,creditAt. cbn [tag headAt]. rewrite p4_eq. apply sst_eq;lia.
Qed.
End lin3e292_odd.

Module lin3e292_sweep.
Import lin3k_phi lin3b1_jump lin3e51_wakef lin3e98_frz0 lin3e107_cfold lin3e233_word lin3e233_middle lin3e240_wake lin3e107_frzv lin3zg_touch lin3e292_room
 lin3e292_space lin3e292_odd lin3e292_even lin3e292_end lin3e292_choose lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition initial_pad (o:bool) p := if o then Nfz (S p) else pad p.
Definition trailing o q p := initial_pad o p+waitDb (heightAt o q p).
Definition totalLen o q p := 8*Lp (widthAt o p)+4*p+22+waitDb (heightAt o q p).
Lemma exact_length o q p : 20<=p ->
 length (fzBL (S p) (trailing o q p))=totalLen o q p.
Proof.
 intro P. unfold trailing,totalLen,fzBL. rewrite !length_app,flat_len,!lpow_length.
 destruct o;cbn [initial_pad widthAt].
 - pose proof (frz_room0 (S p)) as H. cbn [rl rtl length] in H |- *. lia.
 - destruct (even_space p P) as (Y & _ & E & H).
   rewrite E. cbn [rl rtl length] in H |- *. lia.
Qed.
Definition frozenTape o q p (r:side) := fzB (S p) ([S0]^^(trailing o q p) *> r).
Theorem sweep_direct q p I :
 let o:=parity I in
 separation q p -> lin3e233_middle.middle q I ->
 StepOKC (firstOdd q I) (frozenTape o q p) (totalLen o q p) (resultDb o q p I) /\
 (12*Z.of_nat (sizeAt o q p)<=score o q p I)%Z.
Proof.
 intros o A M. destruct (after_contact o q p I A M) as (T & B).
 split;[|exact B].
 rewrite <-(exact_length o q p (proj1 A)).
 refine (finish_word _ _ _ _ _ _ _ _ T).
 unfold frozenTape,trailing. subst o;unfold parity.
 pose proof (proj1 A) as P. destruct (Nat.even (bres I)) eqn:C.
 - destruct (even_space p P) as (Y & EY & F & N0).
   assert (EZ:forall x, fzB (S p) x=lin3e107_frzv.fzV Y x)
     by (intro x;unfold fzB,lin3e107_frzv.fzV;rewrite F;reflexivity).
   unfold before_word. intros W G R l n r. rewrite EZ.
   exact (wakes_even q p I Y _ _ _ _
     (wake_touch p Y ltac:(lia) EY (pad p) (waitDb (heightAt false q p)) N0)
     (fun x=>eq_trans (eq_sym (EZ _)) (fzB_L _ _ x)) (fbehind_L _ _) A M C W G R l n r).
 - exact (dies_odd q p I _ _ _ _ _
     (frozen_dies (S p) _ (waitDb (heightAt true q p)) ltac:(lia) (frz_room0 _))
     (fzB_L (S p) _) (fbehind_L (S p) (waitDb (heightAt true q p))) A M C).
Qed.
End lin3e292_sweep.

Module lin3e292_return.
Import lin3e213_train lin3e233_word lin3e233_middle lin3e77_real lin3e292_room lin3e292_end lin3e136_fs lin3e292_choose lin3m2_ahalf lin3e292_sweep
 lin3e13_turn lin3e242_fall lin3r_rules lin3r_round lin3k_phi lin3e107_cfold lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition backValue (o:bool) q p I B :=
 let e:=sizeAt o q p in
 (Z.of_nat (B+totalLen o q p)+score o q p I-4*Z.of_nat e+
   (if o then 1 else p4 (S e)-4))%Z.
Definition backState (o:bool) e (l:side) a :=
 if o then l {{C}}> [S1] *> [S0]^^a *> lin3e52_even.fzV e 0inf
 else exit4 e l a 0 0inf.
Lemma bare_tape o q p :
 frozenTape o q p 0inf=WOv (S (S p)) *> 0inf.
Proof.
 unfold frozenTape. rewrite zinf,WOv_fzB by lia. reflexivity.
Qed.
Local Opaque p4 score totalLen.
Theorem direct_return q p I W G l n :
 let o:=parity I in let e:=sizeAt o q p in
 separation q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) W G ->
 exists a, 2<=a /\ Z.of_nat a=backValue o q p I (n+clS (firstOdd q I) W+N.to_nat G) /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> WOv (S (S p)) *> 0inf) -[tm]->+
 backState o e l a.
Proof.
 intros o e A M R.
 assert (Q:2<=e) by (unfold e,sizeAt,extent,heightAt,widthAt;destruct o;destruct A;lia).
 destruct (sweep_direct q p I A M) as (S0a & H). fold o e in S0a,H.
 rewrite <-(bare_tape o q p).
 unfold backValue. fold e.
 destruct o.
 - destruct (freeze_V_blank _ _ _ e (score true q p I) Q S0a H W G R l [] n)
    as (a & Run & Eq).
   exists (S a). split;[lia|]. split;[lia|].
   unfold lin3w_wipe.CHr in Run. change (rs (repeat Tp a) _) with
     (rs (tl0 (repeat Tp (S a))) (lin3e52_even.fzV e 0inf)) in Run.
   rewrite rs_tl0_rep in Run. exact Run.
 - assert (U: (0<=p4 (S e))%Z) by (pose proof (four_pos (S e));lia).
   destruct (death_1_blank _ _ _ e (score false q p I) Q 0 S0a ltac:(lia) W G R l n)
     as (a & Run & Eq).
   exists a. split;[lia|]. split;[lia|].
   replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in Run by lia. exact Run.
Qed.
End lin3e292_return.

Module lin3e292_price.
Import lin3e20_zone lin3e213_train lin3e216_room lin3e233_middle lin3e292_room lin3e38_lvk lin3e213_contact lin3e233_word lin3e246_phase lin3e292_end
 lin3e292_choose lin3t_round lin3b1_jump lin3r13_psi lin3e190_merge lin3e292_return lin3e237_value lin3e276_enter lin3e257_div lin3e16_turn
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma back_large o q p I B :
 separation q p -> lin3e233_middle.middle q I ->
 p4 (p+q)+2<=backValue o q p I B.
Proof.
 intros A M. destruct (train_ready o _ _ _ A M) as (K & G & _).
 pose proof (proj2 (train_lower _ _ _ K G)) as T.
 set (z:=heightAt o q p). fold (heightAt o q p) in T. fold z in T.
 assert (J:(20<=z)%nat) by (destruct A;unfold z,heightAt,widthAt;destruct o;lia).
 pose proof (p4_lin z ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (compare_p4 (p+q) z ltac:(unfold z,heightAt,widthAt;destruct o;lia)).
 unfold backValue,score,sizeAt. fold z.
 pose proof (four_pos (S (extent o z))).
 unfold exitValue,extent,waitDb in *. destruct o; cbv iota;lia.
Qed.
Definition reading P x g G :=
 price3 P x g / 15 - Z.of_N G - p4 (S (S (Pnx P))) + 4*Z.of_nat (S (Pnx P))+9.
Definition weight P x g G :=
 Z.to_nat (token P x g-5-price3 P x g/15+Z.of_N G).
Lemma read_child P x g G s m :
 let q:=S (Pnx P) in
 measured_child P x g s m ->
 reading P x g G=atOdd q s G /\
 weight P x g G=mass (FO q t1) s (N.to_nat m) (N.to_nat G).
Proof.
 intros q (_ & E & J). fold q in E.
 assert (D:price3 P x g/15=psi (FO q tE) s) by lia.
 unfold reading,weight,atOdd. fold q. rewrite D. split;[reflexivity|].
 pose proof (psi_t1 q s) as T. unfold psi in T. unfold psi,mass. lia.
Qed.
Lemma read_odd P x g G s m l r c :
 let q:=S (Pnx P) in let I:=reading P x g G in
 measured_child P x g s m -> stoppedOdd q r c l s m G ->
 lin3e233_middle.middle q I /\ holding (firstOdd q I) (weight P x g G) l r c.
Proof.
 intros q I M R. destruct (read_child P x g G s m M) as (V & B).
 unfold I. rewrite V,B. exact R.
Qed.
End lin3e292_price.

Module lin3e277_rows.
Import lin3e41_tow lin3e257_gate lin3e257_budget lin3r_rules lin3e276_stop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition last_test d r (v:fields) :=
 let '(j,_,a,b):=v in
 match a,b with
 | Some g, Some gf=>5<=dP d /\ short_input (dP d) (outR d r j) g gf
 | _,_=>False
 end.
End lin3e277_rows.

Module lin3e279_rows.
Import lin3e41_tow lin3r_rules lin3e20_zone.
Local Open Scope nat_scope.
Fixpoint child_size (ds:list ldat) :=
 match ds with
 | [] => 0
 | d::t => match t with []=> S (Pnx (dP d)) | _::_=>child_size t end
 end.
End lin3e279_rows.

Module lin3e529_amount.
Import lin3e230_cost lin3e292_price.
Local Open Scope nat_scope.
Definition stopValue P x g gf := reading P x g (Z.to_N (thirdGap P gf)).
Definition stopMass P x g gf := weight P x g (Z.to_N (thirdGap P gf)).
End lin3e529_amount.

Module lin3e626_leaf.
(* The last charged row fixes both coordinates of the register, independently
   of the suffix that will consume it. *)
Import lin3e41_tow lin3e257_gate lin3e281_last lin3e529_amount.
Local Open Scope nat_scope.
Definition leafData ds ss r :=
 match lastRow ds ss r with
 | Some (d,(rs,_,Some g,Some gf),x) =>
     let P:=dP d in let y:=outR d x (length rs) in
     (stopValue P y g gf,stopMass P y g gf)
 | _ => (0%Z,0%nat)
 end.
Definition leafReading ds ss r := fst (leafData ds ss r).
Definition leafMass ds ss r := snd (leafData ds ss r).
End lin3e626_leaf.

Module lin3e529_install.
(* The charged prefix contributes a single list of gaps. Whatever the
   suffix pays, these same gaps restore every row in the prefix. *)
Import lin3r_round lin3r_rules lin3b2_rle lin3e9_inv lin3e9_ret lin3e9_unit lin3e20_asc lin3e20_zone lin3e41_tow lin3e230_enter lin3e233_word lin3e279_rows
 lin3e281_clear lin3e213_contact lin3e626_leaf lin3e223_place lin3b1_jump.
Local Open Scope nat_scope.
Definition positioned ds ss r s n l (F:side->Prop) :=
 exists Bs, ge2 Bs /\ F (ls l (btoks Bs)) /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
   [S0]^^(N.to_nat (bigToken s n-2)) *>
   denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Definition stopped_rows ds ss r s n l Rt dst :=
 let q:=child_size ds in let I:=leafReading ds ss r in
 positioned ds ss r s n l (fun left =>
   lin3e233_middle.middle q I /\
   holding (firstOdd q I) (leafMass ds ss r) left (den Rt 0inf) dst).
Definition run_rows d ds row t r :=
 let P:=dP d in
 forall s n Y, (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=r)%Z ->
 forall l Rt, exists dst,
 upAt P l s n Y (denZ P (zoneT (d::ds) (row::t) []) Rt) -[tm]->+ dst /\
 stopped_rows (d::ds) (row::t) r s n l Rt dst.
End lin3e529_install.

Module lin3e526_stop.
Import lin3e280_gap lin3e281_clear lin3e9_ret lin3e230_cost lin3e292_price lin3e529_install lin3e41_tow lin3e257_budget lin3e277_rows lin3e20_zone lin3e34_tr
 lin3e526_child lin3e258_forecast lin3e276_stop lin3e277_balance lin3e233_word lin3e230_enter lin3r_round lin3e9_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap.
Fixpoint stops d (ds:list ldat) (row:lst) (t:list lst) (r:Z) {struct ds} : Prop :=
 match row with
 | (rs,G,Some g,Some gf) =>
    charged d r rs G g gf /\
    match ds,t with
    | [],[] => last_test d r (brief row)
    | e::es,z::zs => dP e=Pnx (dP d) /\ stops e es z zs (forecast d r (brief row))
    | _,_ => False
    end
 | _ => False
 end.
Fixpoint shortPath d (ds:list ldat) (row:lst) (t:list lst) (r:Z) {struct ds} : Prop :=
 match row with
 | (rs,G,Some g,Some gf) =>
    readyRow d r rs G g gf /\
    match ds,t with
    | [],[] => last_test d r (brief row)
    | e::es,z::zs => dP e=Pnx (dP d) /\ shortPath e es z zs (forecast d r (brief row))
    | _,_ => False
    end
 | _ => False
 end.
Theorem shortPath_sound d ds row t r : shortPath d ds row t r -> run_rows d ds row t r.
Proof.
 revert d row t r. induction ds as [|e es IH];
 intros d [[[rs G] [g|]] [gf|]] t r;try contradiction.
 all: intros [B L] s n Y S0 R l Rt;
      set (P:=dP d) in *;
      destruct (route_child d r rs G g gf s n Y B S0 R)
        as (Bs & u & m & E & T & U & Run).
 - destruct t;[|contradiction]. destruct L as [J A].
   destruct B as (_ & _ & (C & _) & V).
   pose proof (measured_short P _ g gf u m J A C V U) as M.
   eexists. split;[exact (Run l Rt)|].
   exists Bs. split;[exact T|]. split.
   + apply (read_odd P _ g (Z.to_N (thirdGap P gf)) _ _ _ _ _ U).
     split;[exact M|]. unfold upAt. rewrite lin3d31_orbit.phiO_N.
     exact (odd_register (S (Pnx P)) u _ _ _ _ ltac:(unfold P,Pnx;lia) (proj1 U) M).
   + intros v R' P'. replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
     exact (restore_row _ _ _ _ _ _ (N.of_nat (v+2)) R' E).
 - destruct t as [|z zs];[contradiction|]. destruct L as [Size Next].
   destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 B))) U)
     as [A J].
   fold P in Size,A,J. rewrite <-Size in A,J.
   set (tail:=zoneT (e::es) (z::zs) []).
   specialize (Run l (runsZ (Pnx P) tail Rt)).
   destruct (IH e z zs _ Next u m _ A J (ls l (btoks Bs)) Rt)
     as (dst & H & Cs & Ge & End & Back).
   fold tail in H. rewrite Size in H.
   exists dst. split;[exact (progress_trans _ _ _ _ Run H)|].
   exists (Cs++Bs). split;[apply Forall_app;exact (conj Ge T)|]. split.
   + rewrite btoks_app,lin3s3_ret.ls_app3. exact End.
   + intros v R' P'. rewrite gapsR_app,(Back v R' (Pnx P')),(child_coin d r rs G g gf u m U).
     set (row:=(rs,G,Some g,Some gf)).
     set (st:=cleared (e::es) (z::zs) (forecast d r (brief row)) (N.of_nat (v+2))).
     exact (restore_row _ _ _ _ _ _ (coin d r row)
              (runsZ (Pnx P') (zoneT (e::es) st []) R') E).
Qed.
Lemma previous_short d ds row t r : stops d ds row t r -> shortPath d ds row t r.
Proof.
 revert d row t r. induction ds as [|e es IH];
 intros d [[[rs G] [g|]] [gf|]] t r;try contradiction.
 - intros [B L]. destruct t;[exact (conj (old_ready _ _ _ _ _ _ B) L)|contradiction].
 - intros [B L]. destruct t as [|z zs];[contradiction|].
   destruct L as [E U]. exact (conj (old_ready _ _ _ _ _ _ B) (conj E (IH _ _ _ _ U))).
Qed.
End lin3e526_stop.

Module lin3e371_row.
Import lin3b2_rle lin3c3_marker lin3e35_kap lin3e20_zone lin3e216_room lin3e223_place lin3e224_cross lin3e214_end lin3e213_train lin3e359_return lin3e371_end
 lin3e227_above lin3e227_start lin3e227_room lin3e42_fast lin3e25_body lin3e371_drain lin3e34_tr lin3e38_fin lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma upper_space ka z y :
 (3<=ka)%nat -> (10<=z)%nat -> p4 (S (throughD ka z))<=Z.of_nat y ->
 B0of (upperP ka) (M2K ka)<=Z.of_N (N.of_nat (y-2)).
Proof.
 intros K Z0 Y.
 apply large_B0.
 - exact (regA_PL ka 1 K).
 - unfold M2K,upperP. pose proof (Z.div_mod (4^Z.of_nat (Pnx (PK ka)) -
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (4^Z.of_nat (Pnx (PK ka)) -
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)). lia.
 - set (P:=upperP ka).
   assert (Q:(S (S (S (S (S (S (P+P))))))<=S (throughD ka z))%nat).
   { unfold throughD,endHeight,qHigh,P. lia. }
   pose proof (compare_p4 _ _ Q) as H.
   rewrite !fourS,p4plus in H. rewrite fourS in Y.
   pose proof (four_pos P). nia.
Qed.
Local Open Scope nat_scope.
Definition stored e h r Rt := mk6 *> trainE e h r=den Rt 0inf.
Lemma store_train e h r v : Fin r ->
 exists Rt, stored e h r Rt /\
 forall ka, savedRear v (trainE e h r)=denZ (upperP ka) (zStart ka v) Rt.
Proof.
 intro F. assert (H:Fin (mk6 *> trainE e h r)).
 { unfold trainE. apply Fin_app. apply Fin_pow. apply Fin_trainR.
   apply Fin_app. apply Fin_pow. exact F. }
 destruct H as (Rt & E). exists Rt. split;[exact E|]. intro ka.
 change (savedRear v (trainE e h r)=denZ (upperP ka) [([N.of_nat (v-2)],None,None)] Rt).
 rewrite denZ_cons,trailR_one,Nat2N.id. unfold savedRear. rewrite E. reflexivity.
Qed.
End lin3e371_row.

Module lin3e200_edge.
Import lin3e98_train lin3r_rules lin3t_round lin3k_phi lin3e17_any lin3e107_cfold lin3e15_psi lin3e107_cons lin3e190_merge lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition stopped1 q (V:Z) B X n h :=
  okG X /\ length X = q /\ ~ In pBp X /\
  (Ew X - Z.of_nat h = V)%Z /\ full K1 [0] X n h = B /\ h < 4.
Theorem edge_at q V B W n g :
  data K1 [0] q V B W n g -> (0 <= V)%Z ->
  exists X m h, stopped1 q V B X m h /\
  forall l r, packet K1 [0] W l n g r -[tm]->* packet K1 [0] X l m h r.
Proof.
  intros (Nw & H & L & D & E & F) A.
  destruct (settle K1 [0] W n g H Nw D) as (Y & t & b & O & _ & M & T & U & R).
  destruct (jumpS [0] ltac:(repeat constructor) t1 (or_intror eq_refl) Y (N.of_nat b)
    (ne_len W Y Nw M) ltac:(lia)) as (X & j & P & I & Q & C & _ & J).
  rewrite Nat2N.id in J.
  set (h := N.to_nat (N.of_nat b mod 4)) in *.
  assert (Rx : forall l r, packet K1 [0] Y l t b r -[tm]->* packet K1 [0] X l (3*j+t) h r).
  { intros l r. exact (J l t r). }
  exists X,(3*j+t),h. split.
  - pose proof (conserve_K K1 [0] Y t ([S0]^^b) K1 [0] X (3*j+t) ([S0]^^h) Rx) as CX.
    rewrite !lin3e107_cons.len_p1 in CX.
    unfold stopped1, full in *. split; [exact (C O)|]. unfold h in *. repeat split; auto; clear - L M P E T I F U CX;lia.
  - intros. eapply evstep_trans; [apply R|apply Rx].
Qed.
End lin3e200_edge.

Module lin3e200_touch.
Import Individual62 lin3r_rules lin3e35_kap lin3e96_ind lin3e17_val lin3e190_merge lin3e93_sweep lin3e197_turn lin3e197_dash lin3e197_span lin3e72_ind
 lin3e200_size lin3e112_join lin3e91_irr lin3e112_cls lin3e200_edge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition at_irr n G gd := stopped1 (wide (P0K (S (S n)+2)))
  (afterE (P0K (S (S n)+2)) G-Z.of_nat gd)%Z (span (P0K (S (S n)+2)) G+gd).
Lemma short_run n Fb1 G gd W j :
 Nat.even n=false ->
 let p:=P0K (S (S n)+2) in permit p G -> out_spec p G W j ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n Fb1)) (dtsN (S (qE n))) ->
 exists X m h, at_irr n G gd X m h /\
  forall l r, packet K1 [0] W l j gd r -[tm]->* packet K1 [0] X l m h r.
Proof.
 intros E p H (L & V & B) A.
 destruct (train_margin n Fb1 G gd E H A) as (R & I & _).
 pose proof (proj1 (facts n)) as X. fold p in R,I.
 unfold at_irr. fold p.
 apply edge_at;[|lia].
 split; [intro D;rewrite D in L;cbn [length] in L;unfold wide in L;lia|].
 split; [reflexivity|]. split;[exact L|]. split.
 - unfold room. rewrite L. split;[exact R|rewrite V;apply wide_floor,H].
 - unfold full. rewrite V,B. auto.
Qed.
End lin3e200_touch.

Module lin3e200_gap.
Import Individual62 lin3e35_kap lin3e84_seq lin3e96_ind lin3e17_val lin3e98_train lin3e93_sweep lin3e197_dash lin3e72_ind lin3e121_lev lin3e22_chk
 lin3e112_join lin3e91_irr lin3e112_cls lin3e200_touch lin3e24_coord lin3e74_c0 lin3e74_run lin3e72_join lin3e69_seq lin3e56_memo lin3e48_abse.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma sum_four q : exists k, Z.of_N (sumN (dtsN q))+2*Z.of_nat q=4*k.
Proof.
 induction q as [|q [k H]];[exists 0;reflexivity|].
 pose proof (lin3e98_train.six_mod4 q) as M.
 pose proof (N.div_mod (6*lin3e0_fastphi.LpF q) 4 ltac:(lia)).
 cbn [dtsN sumN]. exists (k + Z.of_N (6*lin3e0_fastphi.LpF q/4)+1). lia.
Qed.
Lemma sub_four n : let t:=lp (seqL (S n)) in
 exists k, EvEK t (lin3e23_seq.xqN (S (S n)+2) 0) = 4*k.
Proof.
 intros t. pose proof (memo_seq_closed (S n)) as R.
 pose proof (na_seq (S n)) as N.
 pose proof (EV0_15 (S (S n)) (seqL (S n)) ltac:(lia) R N) as U.
 destruct (EV0_bd (S (S n)) (seqL (S n)) ltac:(lia) R N) as [_ F].
 fold t in U,F.
 exists (EvEK t (lin3e23_seq.xqN (S (S n)+2) 0) / 4). lia.
Qed.
Lemma gap_mod n u : Nat.even n=false ->
 let q:=S (qE n) in let b:=Fb0of n (aEBN n u) in
 gDeath (S (S n)) (seqL (S n)) b (dtsN q) mod 4=2.
Proof.
 intros E q b. destruct (eb_far n u E) as (A & M & _). fold b in A,M.
 destruct (sub_four n) as (w & F).
 destruct (sum_four q) as (s & D).
 destruct (Uout_mod4 (P0K (S (S n)+2))) as (t & T).
 destruct (Kd_mod4 (P0K (S (S n)+2))) as (k & K).
 pose proof (lp_S n) as L.
 destruct (memo_seq_closed (S n)) as (_ & J & H & _).
 pose proof (lev_a4 (S (S n)) (seqL (S n)) ltac:(lia) J H) as P.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in P by lia.
 unfold gDeath,Fb1I. rewrite dtsN_length,F,T,K. lia.
Qed.
Theorem two n u G gd X m h : Nat.even n=false ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 at_irr n G gd X m h -> h=2%nat.
Proof.
 intros E B (_ & _ & _ & V & _ & H). destruct (Ew4 X) as (a & A).
 pose proof (gap_mod n u E) as J. cbv zeta in J. rewrite <- B in J.
 unfold afterE in V. lia.
Qed.
Local Open Scope nat_scope.
End lin3e200_gap.

Module lin3e249_end.
Import lin3e82_word lin3e107_cfold lin3e240_wake lin3e213_train lin3e240_train lin3e214_end lin3e240_finish lin3e249_guard lin3e126_foldz
 lin3e133_foldv lin3e133_vlife lin3e249_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition endV5 z J := -8*J-16+32*p4 z.
Definition out5 z J g : sst := (KE,[],(2+z)%nat,endV5 z J-Z.of_nat g).
Lemma end5_guard z J g : (10<=z)%nat ->
 bres J=2%nat -> p4 z<=32*J -> 2*J<=7*p4 z -> p4 z<=Z.of_nat g ->
 vendV (phase4 z J) (N.of_nat g)=Some (out5 z J g).
Proof.
 intros Z0 B L U G.
 pose proof (scale_square z Z0) as SQ.
 assert (A:4*(mdeZ (Z.of_nat z)+1)+12*Z.of_nat z+64<=p4 z) by (unfold mdeZ;nia).
 unfold vendV,phase4. cbv zeta.
 assert (H:lval [0%nat] z J=J+2) by (unfold lval;rewrite B;change (hv [0%nat]) with 0;lia).
 rewrite H. replace (Z.of_N (N.of_nat g)) with (Z.of_nat g) by lia.
 repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end. reflexivity.
Qed.
Theorem behind5 q p I g : scales5 q p -> within5 q I -> p4 (p+q)<=Z.of_nat g ->
 wake_step [] q I p=Some (awake q p I) /\
 StepOKC (awake q p I) (fbehindV p g) (length (fbVL p g))
    (out5 (p+q) (trainValue4 q p I) g).
Proof.
 intros H M G.
 destruct (wake5_guards _ _ _ H M) as (Low & Gate & _).
 destruct (train5_bounds _ _ _ H M) as (B & A & U).
 pose proof (four_pos q). pose proof (four_pos (p+q)).
 destruct (awake_train _ _ _ (proj1 H) Low ltac:(lia) ltac:(lia)) as (E & T).
 split;[exact E|]. pose proof (vtrainC_ok _ _ _ T) as R. rewrite dts_dtsN in R.
 assert (K:(10<=p+q)%nat) by (destruct H as ((P & _) & _);lia).
 pose proof (vendVC_ok _ _ _ (end5_guard _ _ g K B A U G)) as D. rewrite Nat2N.id in D.
 rewrite fbVL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
End lin3e249_end.

Module lin3e234_fall.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3r19_jump lin3e190_merge lin3e213_contact lin3e9_inv
 lin3m2_ahalf.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition overflow3 l Bs q a g r :=
 ls l (btoks Bs) {{C}}> [S1] *> [S0]^^(N.to_nat a) *> WOv q *> [S0]^^g *> r.
Lemma even_fall q s m h V B :
 (s<=maxSN (evenF q))%N ->
 offset (evenF q) s h=(V+lin3e190_merge.bias [] q tE)%Z ->
 mass (evenF q) s m h=B ->
 (V+Z.of_nat (cOv q)<=base q)%Z ->
 let g:=Z.to_nat (base q-V-Z.of_nat (cOv q)) in
 let a:=N.of_nat (5+3*N.to_nat s+m) in
 (Z.of_N a=5+Z.of_nat B+V+lin3e190_merge.bias [] q tE)%Z /\ (2<=a)%N /\
 forall l Bs r, scene (evenF q) s (ls l (btoks Bs)) m h r -[tm]->+
 overflow3 l Bs q a g r.
Proof.
 intros T D M H g a.
 split.
 - unfold offset,psi in D. unfold mass in M. unfold a. lia.
 - split;[unfold a;lia|].
 intros l Bs r.
 assert (J:N.to_nat s<Lp q).
 { change (s<=LpN q-1)%N in T. pose proof (LpN_pos q). rewrite LpN_eq in *. lia. }
 pose proof (bc_ovf_x q (N.to_nat s) l (btoks Bs) m g r J) as R.
 pose proof (usedFN_eq (FE q tE) (N.to_nat s) (N.to_nat s)) as E. rewrite N2Nat.id in E.
 pose proof (used_psi (evenF q) s s (or_introl eq_refl) T (N.le_refl _)) as U.
 rewrite N.sub_diag in U.
 replace (usedF (FE q tE) (N.to_nat s) (N.to_nat s)+cOv q+g) with h in R
   by (unfold g,base,offset,evenF in *;lia).
 pose proof (phiFN_eq (FE q tE) (N.to_nat s)) as F. rewrite N2Nat.id in F.
 unfold scene,evenF. rewrite F. cbn [phiF fst snd].
 eapply progress_evstep_trans;[exact R|].
 unfold overflow3,lin3w_wipe.CHr.
 rewrite <- (app_nil_r (repeat Tp _)),rs_repP. cbn [rs].
 replace (N.to_nat a) with (S (S (3+(3*N.to_nat s+m)))) by (unfold a;lia).
 apply evstep_refl.
Qed.
End lin3e234_fall.

Module lin3e249_count.
Import lin3r_rules lin3r_round lin3k_phi lin3e82_word lin3e240_wake lin3s3_vdesc lin3e133_vlife lin3e133_foldv lin3e93_sweep lin3e133_vcell.
Local Open Scope nat_scope.
Theorem wake_V p Y Hd q I g a :
 1<=p -> Tp::T1::Y=XV p (2*Lp p-1) -> wake_step Hd q I p=Some a ->
 before_word (KE,Hd,q,I) (fun r=>fzW p Y ([S0]^^(NV p+g) *> r))
   (length (fzWL p Y (NV p+g))) (fbehindV p g) (length (fbVL p g)) a.
Proof.
 intros P EY. exact (wake_word p Y _ _ _ _ Hd q I a
   (v_wakes p Y P EY g) (fzW_L p Y _) (fbehindV_L p g)).
Qed.
End lin3e249_count.

Module lin3e249_pass.
Import lin3r_rules lin3k_phi lin3e107_cfold lin3e240_wake lin3e213_contact lin3e240_finish lin3e249_guard lin3e133_foldv lin3e133_vlife lin3e249_count
 lin3e249_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition through5 q p I g := out5 (p+q) (trainValue4 q p I) g.
Definition word5 p g := 8*Lp p+4*p+14+g.
Theorem frozenV_sweep q p I g :
 scales5 q p -> within5 q I -> (p4 (p+q)<=Z.of_nat g)%Z ->
 StepOKC (waking q I) (fun r=>lin3e52_even.fzV (S p) ([S0]^^(NV p+g) *> r))
    (word5 p g) (through5 q p I g).
Proof.
 intros H M D.
 assert (P:1<=p) by (destruct H as ((P & _) & _);lia).
 destruct (behind5 _ _ I g H M D) as (E & T).
 destruct (fzV_fzW p P) as (Y & EY & EF).
 pose proof (finish_word _ _ _ _ _ _ _ (wake_V p Y [] q _ g _ P EY E) T) as Run.
 rewrite (fzWL_len p Y P EY g) in Run. unfold StepOKC. intros W G R l n r. rewrite EF.
 exact (Run W G R l n r).
Qed.
Definition left5 q p D B g :=
 holding (through5 q p (value q D) g) (B+word5 p g).
End lin3e249_pass.

Module lin3e249_room.
Import lin3e82_word lin3e213_train lin3e213_contact lin3e249_end lin3m2_ahalf lin3e190_merge lin3e38_lvk lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition blank5 z := Z.to_nat (p4 z).
Definition extra5 z := 64*blank5 z.
Definition final5 z := 2+z.
Definition net5 z J := (endV5 z J-65*p4 z)%Z.
Lemma blank5_eq z : Z.of_nat (blank5 z)=p4 z.
Proof. unfold blank5. pose proof (four_pos z). lia. Qed.
Lemma room5 z J W G v :
 let f:=final5 z in let V:=net5 z J in let g:=N.to_nat G+extra5 z in
 10<=z -> (p4 z<=32*J /\ 2*J<=7*p4 z)%Z ->
 Rep (out5 z J (blank5 z)) W G ->
 data KE [] f V (full KE [] W v g) W v g /\
 (V+Z.of_nat (cOv f)<=base f)%Z.
Proof.
 intros f V g K (L & U) (X & A & _ & E).
 change (length W=f) in A.
 change (Eh [] W=(endV5 z J-Z.of_nat (blank5 z)+Z.of_N G)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 pose proof (lin3e38_lvk.p4_lin z ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (blank5_eq z). pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 assert (F:f=2+z) by reflexivity.
 unfold net5 in V. unfold endV5 in V,E. unfold extra5 in g.
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact A|].
   split;[unfold room,g;lia|]. split;[unfold g,V;lia|reflexivity].
 - unfold V. lia.
Qed.
End lin3e249_room.

Module lin3e249_fall.
Import lin3r_rules lin3r_round lin3t_round lin3b2_rle lin3e9_inv lin3e107_cfold lin3e213_contact lin3e240_finish lin3e249_guard lin3e249_range
 lin3e249_end lin3m2_ahalf lin3e249_pass lin3e190_merge lin3e234_fall lin3e249_room lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition overflow5 l f a := ls l (btoks []) {{C}}> [S1] *> [S0]^^(N.to_nat a) *> WOv f *> 0inf.
Definition token5 q p D B :=
 let z:=p+q in let J:=trainValue4 q p (value q D) in
 (5+Z.of_nat (B+word5 p 0)+endV5 z J+lin3e190_merge.bias [] (final5 z) tE)%Z.
Lemma down5 q p D B l c :
 let z:=p+q in let I:=value q D in
 scales5 q p -> within5 q I ->
 left5 q p D B (blank5 z) l 0inf c ->
 exists a, (2<=a)%N /\ Z.of_N a=token5 q p D B /\
 c -[tm]->+ overflow5 l (final5 z) a.
Proof.
 intros z I H M (W & G & v & R & A & ->).
 destruct (train5_bounds _ _ _ H M) as (_ & L & U).
 assert (K:10<=z) by (destruct H as ((P & _) & _);unfold z;lia).
 set (J:=trainValue4 q p I) in *.
 destruct (room5 z J W G v K (conj L U) R) as (C & E).
 destruct (discard KE [] _ _ _ W v _ l 0inf ltac:(discriminate) C)
  as (s & m & h & _ & O & Y & T & Run).
 destruct (even_fall _ _ _ _ _ _ O Y T E) as (X & F & V).
 eexists. split;[exact F|]. split.
 - rewrite X. change (v+cl KE [] W+N.to_nat G=B+word5 p (blank5 z)) in A.
   unfold token5. fold z I J. pose proof (blank5_eq z).
   unfold full,net5,extra5,word5 in *. lia.
 - specialize (V l [] 0inf). unfold overflow3 in V. rewrite zeros_inf in V.
   unfold packet in Run. rewrite zeros_inf in Run. rewrite zeros_inf.
   exact (evstep_progress_trans _ _ _ _ Run V).
Qed.
Theorem overflowV q p D B l c :
 scales5 q p -> within5 q (value q D) ->
 holding (KE,[],q,value q D) B l (lin3e52_even.fzV (S p) 0inf) c ->
 exists a, (2<=a)%N /\ Z.of_N a=token5 q p D B /\
 c -[tm]->+ overflow5 l (final5 (p+q)) a.
Proof.
 intros H M R.
 pose proof (frozenV_sweep q p _ (blank5 (p+q)) H M ltac:(rewrite blank5_eq;lia)) as Run.
 destruct (pass_word _ _ _ _ B l 0inf c Run) as (d & T & A).
 { rewrite zeros_inf. exact R. }
 destruct (down5 q p D B l d H M A) as (a & F & E & V).
 exists a. exact (conj F (conj E (evstep_progress_trans _ _ _ _ T V))).
Qed.
End lin3e249_fall.

Module lin3e351_mass.
Import lin3e233_pass lin3e107_cfold lin3e200_gap lin3e212_upper lin3e17_val.
Local Open Scope nat_scope.
Lemma object_mod p b : (Z.of_nat (olen1 (lastObj p b)) mod 4=(Z.of_nat b+3) mod 4)%Z.
Proof.
 unfold lastObj. cbn [olen1]. rewrite Nat2N.id.
 pose proof (lin3e212_upper.train_cost (dtsN (S (S p)))) as T.
 rewrite dtsN_length in T. destruct (sum_four (S (S p))) as (k & K). lia.
Qed.
End lin3e351_mass.

Module lin3e529_send.
Import lin3e213_contact lin3e203_ret lin3e359_return lin3e366_train lin3e366_drop lin3e371_row lin3e233_mark lin3r_rules lin3r_round lin3t_round lin3b2_rle
 lin3e233_word lin3e107_cfold lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 billD.
Definition pricePair q e I B :=
 let p:=e-2 in (returnD q p I B,billD (sizeD q p) (valueD p I)).
Definition paidOut z h (pr:Z*Z) y f :=
 (p4 (S z)<=Z.of_nat y /\ Z.of_nat y=fst pr /\
  0<=snd pr<=power z /\ Z.of_nat f=Z.of_nat h-snd pr)%Z.
Theorem exact_back q I B e h r Rt c l :
 let z:=sizeD q (e-2) in
 scales3 q (e-2) -> stored e h r Rt -> (2*power z<=Z.of_nat h)%Z ->
 lin3e233_middle.middle q I -> holding (firstOdd q I) B l (den Rt 0inf) c ->
 exists y f, paidOut z h (pricePair q e I B) y f /\
 c -[tm]->* lin3w_wipe.CHr l [2;y] [Tp] (end_train z f r).
Proof.
 intros z Scale Tail Budget M (W & N & j & R & Mass & ->).
 destruct (train_return _ _ _ _ _ h Scale M R Budget) as ((Range & Cost) & Path).
 unfold stored,trainE in Tail. replace (e-1) with (S (e-2)) in Tail by (destruct Scale;lia).
 rewrite <-Tail. destruct (Path l j r) as (y & (Low & Price) & Run).
 eexists. eexists. split;[|exact Run].
 cbn [clS firstOdd] in Mass. rewrite Mass in Price.
 exact (conj Low (conj Price (conj Range Cost))).
Qed.
End lin3e529_send.

Module lin3e529_rows.
Import lin3e279_rows lin3e626_leaf lin3e529_send.
Local Open Scope nat_scope.
Definition quote ds ss r e :=
 pricePair (child_size ds) e (leafReading ds ss r) (leafMass ds ss r).
End lin3e529_rows.

Module lin3e391_narrow.
Import lin3e38_sz lin3e41_tow lin3e42_fast lin3e288_class lin3e229_hit lin3e271_full lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque hitValue train_cost.
Lemma narrow_value d b c x :
 let P:=dP d in
 LvD d -> RegA P -> 0<=b<=x -> 0<=c -> c<=dM d -> x<=dM d ->
 0<=hitValue P x (Z.of_N (train_cost P b c)) /\
 4*hitValue P x (Z.of_N (train_cost P b c))<=p4 (2*S P+2).
Proof.
 intros P D [R _] B C U V.
 pose proof (max_width d D) as W. fold P in W.
 pose proof (train_price _ b c D (proj1 B) C) as T. fold P in T.
 rewrite T,hit_closed by exact R.
 split;[exact (proj1 (hit_band _ _ _ _ R B C ltac:(lia) ltac:(lia)))|].
 rewrite p4_eq. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 pose proof (A_big _ R).
 assert (E:4*x<=4^Z.of_nat P) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) E). nia.
Qed.
End lin3e391_narrow.

Module lin3e233_end.
Import lin3e17_val lin3e82_word lin3e233_middle lin3e233_word lin3e233_mark lin3e233_train lin3e107_sweep lin3e51_sweepv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition after3 q p I b : sst :=
 (KE,[],(3+z3 q p)%nat,-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b).
Theorem end3 q p I b : scales3 q p -> middle q I -> p4 p<=Z.of_nat b ->
 vobjX (firstOdd q I) (OA (dtsN (S (S p))) (N.of_nat b))=Some (after3 q p I b).
Proof.
 intros H M F.
 change (match vtrain (firstOdd q I) (dtsN (S (S p))) with
   | Some v=>vend v true (N.of_nat b) | None=>None end=Some (after3 q p I b)).
 rewrite (sweep3 q p I H M).
 destruct (train3_range q p I H M) as (R & A & B).
 destruct (end3_price _ _ H) as (E & D).
 set (z:=z3 q p) in *. set (J:=train3 p I) in *.
 set (L:=lval [0%nat] z J).
 assert (W:L=J+2) by (unfold L,lval;rewrite R;change (hv [0%nat]) with 0;lia).
 assert (X:0<=mdZ (Z.of_nat z)) by (unfold mdZ;nia).
 unfold firstOdd,vend,after3. cbv zeta. fold z J L. rewrite R.
 cbn [Nat.even]. change (Z.of_nat 0) with 0. change (Z.of_nat 2) with 2.
 replace (Z.of_N (N.of_nat b)) with (Z.of_nat b) by lia.
 repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end. reflexivity.
Qed.
End lin3e233_end.

Module lin3e409_rows.
Import lin3b2_rle lin3c3_marker lin3e25_body lin3e197_span.
Local Open Scope nat_scope.
Lemma finite_after h : Fin (mk6 *> lin3e197_span.behind h 0 0inf).
Proof.
 apply Fin_app. unfold lin3e197_span.behind. apply Fin_pow. apply Fin_trainR.
 apply Fin_app. apply Fin_pow. apply Fin_app. apply Fin_pow. exists (@nil run);reflexivity.
Qed.
End lin3e409_rows.

Module lin3e247_paid.
Import lin3e38_lvk lin3e213_train lin3e233_mark lin3e233_train lin3e233_middle lin3r_rules lin3e93_sweep.
Local Open Scope nat_scope.
Definition paid4 p:=Z.to_nat (p4 p).
Lemma paid4_eq p : Z.of_nat (paid4 p)=p4 p.
Proof. unfold paid4. rewrite Z2Nat.id;[reflexivity|pose proof (four_pos p);lia]. Qed.
Definition rest5 p b r := [S0]^^(b-paid4 p) *> r.
Definition size5 q p:=3+z3 q p.
Definition signal5 q p I b:=(-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b)%Z.
Lemma signal_band q p I b :
 let f:=size5 q p in let V:=signal5 q p I b in
 scales3 q p -> lin3e233_middle.middle q I -> (Z.of_nat b<=p4 (z3 q p))%Z ->
 (p4 f<=3*V /\ 16*V<=31*p4 f)%Z.
Proof.
 intros f V A M H.
 destruct (train3_range q p I A M) as (_ & B & J).
 set (z:=z3 q p) in *.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 assert (R:(p4 f=64*p4 z)%Z) by (change (p4 (S (S (S z)))=64*p4 z)%Z;rewrite !fourS;lia).
 unfold signal5 in V. fold z in V. lia.
Qed.
End lin3e247_paid.

Module lin3e426_down.
Import lin3m2_ahalf lin3e233_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition final_val q p I b :=
 (-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b)%Z.
Definition bare f (l:side) a := l {{C}}> [S1] *> [S0]^^(N.to_nat a) *> WOv f *> 0inf.
End lin3e426_down.

Module lin3e53_e3.
Local Open Scope N_scope.
Definition e3_mp0 : N := 0x55f4ccab77777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777d16fb86fffcaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc52048b05b4cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccae2409356c1dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddcd9b7.
Definition e3_P : nat := N.to_nat 1022327.
End lin3e53_e3.

Module lin3e354_absorb.
Import lin3e17_val lin3e51_wake lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e213_train lin3d31_death lin3d0_closure lin3e107_cons
 lin3e107_cfold lin3e82_word lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma absorb_exact q p W m X k :
 length W=S q ->
 (forall l r,
 cfgR l m (enc (2::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> r)) -[tm]->*
 cfgR l k (lin3e82_word.regP [0] X) (tc t1 *> r)) ->
 k + cl K1 [0] X = m + rl (enc (2::dg W)) + (6*Lp p + trainMass p + 14).
Proof.
 intros L H.
 pose proof (conserve_R m (enc (2::dg W)) ([S0]^^(6*Lp p)++trainL (dts p)++DdE)
   k (lin3e82_word.regP [0] X) (tc t1)) as A.
 specialize (A ltac:(intros l r;rewrite !Str_app_assoc,<-trainR_L;exact (H l r))).
 rewrite !length_app,lpow_length,<-dts_dtsN,trainL_len in A.
 change (length DdE) with 14 in A.
 change (k+(rl (lin3e82_word.regP [0] X)+length (tc t1))=m+rl (enc (2::dg W))+(6*Lp p+tlenN (dtsN p)+14)).
 cbn [length] in A |- *. lia.
Qed.
End lin3e354_absorb.

Module lin3e354_exit.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e17_any lin3e213_contact lin3e213_train lin3e221_loop lin3e224_cross lin3d0_closure lin3e225_path
 lin3e226_train lin3e226_descent lin3e226_space lin3e107_cfold lin3e231_size lin3e351_mass lin3e233_pass lin3e226_exit lin3e354_absorb lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma flat_fee p : 10<=p ->
 (Z.of_nat (6*Lp p+trainMass p+14) mod 4=0)%Z.
Proof.
 destruct p as [|[|p]];intro H;try lia.
 pose proof (object_mod p 0) as O. unfold lastObj in O. cbn [olen1] in O.
 rewrite Nat2N.id in O. unfold trainMass. cbn [Lp]. lia.
Qed.
Theorem exit_width n D W g :
 let q:=qHigh (level n) in let p:=childP n in let e:=exitSize n in
 let E:=trainResult q p (value q D) in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 length W=S q -> (Ew W=4*value q D+4)%Z ->
 (32*p4 e<=Z.of_nat g)%Z ->
 forall l m r, (Z.of_nat m<=256*p4 q+3)%Z -> exists y b,
 highReturn p l m W g r -[tm]->+ stackExit n l y b r /\
 (p4 e<=Z.of_nat y<=16*p4 e)%Z /\ Z.of_nat b=(Z.of_nat g-exitCost e E)%Z /\
 (16*p4 e<=Z.of_nat b)%Z /\
 ((Z.of_nat y+Z.of_nat b) mod 4=(Z.of_nat (m+rl (enc (2%nat::dg W)))+Z.of_nat g) mod 4)%Z.
Proof.
 intros q p e E R L V G l m r M.
 pose proof (parent_range n D R) as H.
 destruct (parent_train _ _ _ _ H L V) as (X & k & LX & EX & T).
 pose proof (train_floor _ _ _ H) as F.
 assert (Q:5<=e) by (unfold e,exitSize,trainExit;pose proof (proj1 (exit_scale n));lia).
 destruct (train_descent e E X g Q LX EX F G l (3*k+m) r) as (y & b & A & Y & U & B).
 assert (J:10<=p<=q) by (destruct H as (I & J & _);fold q p in I,J;lia).
 pose proof (token_bound q p W m X (3*k+m) J L LX M (fun l r=>T l m r)) as Z0.
 rewrite EX in Z0. fold e E in Z0.
 pose proof (absorb_exact q p W m X (3*k+m) L (fun l r=>T l m r)) as A0.
 exists y,b. split. 2:{
   split;[split;[exact U|rewrite Y;exact Z0]|].
   destruct B as (B & C). split;[exact B|]. split;[exact C|].
   pose proof (flat_fee p (proj1 J)) as Fee.
   rewrite Y,B. unfold exitCost,exitToken. rewrite A0. lia. }
 exact (evstep_progress_trans _ _ _ _ (T l m ([S0]^^g *> r)) A).
Qed.
End lin3e354_exit.

Module lin3e354_return.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e17_any lin3s7_blk lin3e190_merge lin3e213_contact lin3d31_child lin3d25_comp lin3d27_death
 lin3e79_room lin3e225_born lin3e197_dash lin3d0_closure lin3e225_resume lin3e82_word lin3e136_gap lin3e354_saved lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem returned_width q d B p A t c G :
 2<=p -> (0<value q d)%Z -> collisionData q d B p A t c ->
 (10*Z.of_N (LpN p)<=Z.of_nat G)%Z ->
 exists W g, length W=S q /\ (Ew W=4*value q d+4)%Z /\
 Z.of_nat g=(Z.of_nat G-chargeChild p c)%Z /\
 3+t+rl (enc (2::dg W))=B+6 /\
 forall l r, childAt p A t (G-c) l r -[tm]->+ afterReturn p l t W g r.
Proof.
 intros P V (X & h & b & L & Stop & _ & C & T & -> & F) H.
 destruct (saved_cells _ _ _ _ _ _ _ _ Stop V T) as (W & Len & Val & Cells & Eq).
 pose proof (LpN_pos p). pose proof (KdU_bnd p ltac:(lia)) as K.
 assert (D:(Kd p<=Z.of_nat (G-c)-Uout p)%Z) by lia.
 exists W,(Z.to_nat (Z.of_nat G-chargeChild p c)). split;[exact Len|].
 split;[exact Val|]. split;[unfold chargeChild;lia|].
 split.
 { destruct Stop as (_ & LX & _ & _ & Full & _).
   unfold full in Full. rewrite cl_P in Full by (discriminate || reflexivity).
   cbn [hc tlen kT tc length] in Full.
   change (3+t+(5+rl (enc (dg W)))=B+6). rewrite rl_dg,Len. lia. }
 intros l r.
 destruct (child_resume p l _ (3+t) (G-c) r P F D) as (g & E & Run).
 rewrite Eq,restore,all_train in Run.
 replace (S (p-1)) with p in Run by lia.
 replace (Z.to_nat (Z.of_nat G-chargeChild p c)) with g by
  (pose proof (LpN_pos p);unfold chargeChild;lia).
 unfold afterReturn,childAt. rewrite Eq. exact Run.
Qed.
End lin3e354_return.

Module lin3e249_size.
Import lin3e213_train lin3e216_room lin3e249_guard lin3e240_guard.
Local Open Scope nat_scope.
Definition lastV := N.to_nat 1022326.
Lemma lastV_eq : lin3e53_e3.e3_P=S lastV.
Proof. unfold lastV,lin3e53_e3.e3_P. lia. Qed.
Lemma last_separation q p : 10<=p -> p+5<=q<=2*p -> scales5 q p.
Proof.
 intros P K. split;[unfold scales4;lia|].
 pose proof (compare_p4 (S (S (S (S (S p))))) q ltac:(lia)) as G.
 rewrite !fourS in G. lia.
Qed.
End lin3e249_size.

Module lin3e231_rear.
Import lin3r_rules lin3b2_rle lin3e36_res lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e227_above lin3e25_body lin3e227_start.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma saved_exact n y b r : Fin r ->
 exists Rt, tailAt n b r=den Rt 0inf /\ savedRear y (lin3e197_span.behind (exitSize n) b r) =
    denZ (upperP (level n)) (zStart (level n) y) Rt.
Proof.
 intro R. assert (H:Fin (tailAt n b r)).
 { unfold tailAt,lin3e197_span.behind.
   apply Fin_app. apply Fin_pow. apply Fin_trainR. apply Fin_app.
   apply Fin_pow. apply Fin_app. apply Fin_pow. exact R. }
 destruct H as (Rt & E). exists Rt. split;[exact E|].
 change (savedRear y (lin3e197_span.behind (exitSize n) b r) = denZ (upperP (level n)) [([N.of_nat (y-2)],None,None)] Rt).
 rewrite denZ_cons,trailR_one,Nat2N.id.
 unfold savedRear,tailAt in *. rewrite E. reflexivity.
Qed.
End lin3e231_rear.

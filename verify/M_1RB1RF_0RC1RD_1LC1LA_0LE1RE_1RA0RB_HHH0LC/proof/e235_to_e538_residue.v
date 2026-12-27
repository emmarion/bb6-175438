(* 49 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi e106_to_e194_cut e12_to_e17_bval e17_to_f74_low
 e184_to_e227_upper e197_to_e213_contact e210_to_e221_start e222_to_e364_carry e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature
 e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e22_to_e55_even e232_to_e493_land e234_to_h08_back e239_to_e506_start e267_to_e581_range
 e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e38_to_e579_speed e38_to_e772_index e39_to_e365_tight e39_to_e523_paid e39_to_w08_pow
 e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e235_resume.
Import lin3m2_ahalf lin3e234_scale.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition keep3 n g r := WOv (even3 n) *> [S0]^^g *> r.
End lin3e235_resume.

Module lin3e237_meet.
Import lin3r_rules lin3r_round lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e228_loop
 lin3e229_facts lin3e230_cross lin3e230_fire lin3e230_loop lin3e236_measure lin3e236_fresh lin3e236_turns lin3e236_deposit lin3e237_cycle
 lin3e237_amount lin3e230_cost lin3e230_enter lin3e221_loop lin3e223_cycle lin3e224_rear lin3e226_space lin3e229_window lin3e229_test lin3e93_sweep.
Local Open Scope nat_scope.
Definition linked3 ka N k i t l Rt rs y dst :=
 let st:=triple ka i t rs y in let P:=upperP ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let d:=balanceAt ka j v in let u0:=last rs 0%Z in
 exists g gf u x Bs rho m s inc,
 let G:=Z.to_N (thirdGap P gf) in
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka d (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka d st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) (Z.of_N G-Z.of_N (bOf (third ka) s)) (Z.of_N (deposit s m inc)) /\
 dst=upAt (front3 ka) (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs)) s (inc+m)%N
   G (den Rt 0inf).
Theorem meet_third n N k i t l Rt rs y c j w :
 let ka:=level n in let st:=triple ka i t rs y in let b:=thrice fourMore k in
 let u:=thrice nextEight i in let v:=thrice twoExtra t in
 (p4 (exitSize n)<=Z.of_nat y)%Z -> rs<>[] ->
 lifts ka w -> 2*b<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S (length rs))<=17*j ->
 Loop n N k i t l Rt (freshL rs y) c ->
 length (rsOf st)=S (S (length rs)) /\ ready4 ka i t rs y /\
 passesU ka w (balanceAt ka u v) st /\
 exists dst, c -[tm]->+ dst /\ linked3 ka N k i t l Rt rs y dst.
Proof.
 intros ka st b u v Y R W J V A L H.
 destruct (fresh_turns n N k i t l Rt rs y c j w Y W J V A L H)
   as (Len & Pass & F & G & Ready & top & P & H3).
 destruct (measured_loop n N b u v l Rt st top y w H3 F Pass G)
   as (dst & Q & rs0 & g & gf & a & x & Bs & rho & m & s & inc & E & C & B & T & M & D & Z0).
 assert (S0a:trainGap st=g) by (rewrite E;reflexivity).
 assert (S1a:backGap st=gf) by (rewrite E;reflexivity).
 pose proof (measure_cycle ka i t rs y g gf rho m s inc ltac:(unfold ka,level;lia)
   R Ready S0a S1a D M) as Values.
 split;[exact Len|]. split;[exact Ready|]. split;[exact Pass|].
 exists dst. split;[exact (progress_trans _ _ _ _ P Q)|].
 unfold linked3. cbv zeta. fold st b u v.
 exists g. exists gf,a,x,Bs,rho,m. exists s. exists inc.
 assert (Es:rsOf st=rs0) by (rewrite E;reflexivity). rewrite Es.
 exact (conj E (conj C (conj B (conj T (conj M (conj D (conj Values Z0))))))).
Qed.
End lin3e237_meet.

Module lin3e237_next.
Import lin3r_rules lin3e38_up lin3e223_place lin3e227_relay lin3e228_loop lin3e230_fire lin3e236_fresh lin3e236_turns lin3e236_back lin3e236_push
 lin3e237_affine lin3e237_amount lin3e221_loop lin3e223_cycle lin3e226_space lin3e229_window lin3e229_test lin3e237_meet lin3e232_upper lin3e93_sweep.
Local Open Scope nat_scope.
Lemma reenter3 n b :
 (p4 (third (level n))<=2*Z.of_N (b-2))%Z ->
 (p4 (exitSize n)<=Z.of_nat (N.to_nat b))%Z.
Proof.
 intro H. pose proof (separate n) as G. cbv zeta in G.
 pose proof (lin3e213_train.four_pos (upperP (level n))).
 pose proof (lin3e213_train.four_pos (exitSize n)). lia.
Qed.
Theorem next_meet n N k i t l Rt rs y a h c j w :
 let ka:=level n in let rs':=after3 ka i t rs y in
 let k':=fourth fourMore k in let i':=fourth nextEight i in let t':=fourth twoExtra t in
 let y':=N.to_nat a in let R':=stored3 ka h Rt in
 let st:=triple ka i' t' rs' y' in
 rs<>[] -> ready4 ka i t rs y ->
 issued ka (thrice nextEight i) (thrice twoExtra t) (triple ka i t rs y) a h ->
 (p4 (third ka)<=2*Z.of_N (a-2))%Z ->
 lifts ka w -> 2*thrice fourMore k'<=N -> window ka i' t' (S (S (S j))) ->
 2<=j -> length rs'=S (S (length rs)) -> S (S (length rs'))<=17*j ->
 Loop n N k' i' t' l R' (freshL rs' y') c ->
 last rs' 0%Z=next3 ka (last rs 0%Z) /\
 synced ka (last rs' 0%Z) (Z.of_nat (y'-2)) /\
 balance3 ka (last rs' 0%Z) (Z.of_nat (y'-2))=budget3 ka (last rs 0%Z) /\
 length (rsOf st)=S (S (length rs')) /\ ready4 ka i' t' rs' y' /\
 passesU ka w (balanceAt ka (thrice nextEight i') (thrice twoExtra t')) st /\
 exists dst, c -[tm]->+ dst /\ linked3 ka N k' i' t' l R' rs' y' dst.
Proof.
 intros ka rs' k' i' t' y' R' st R H M B W J V A D L U.
 destruct (issued_sync ka i t rs y a h ltac:(unfold ka,level;lia) R H M)
   as (T & E & X & Sync).
 fold rs' in E,Sync.
 split;[exact E|]. split.
 - replace (Z.of_nat (y'-2)) with (Z.of_N a-2)%Z by (unfold y';lia). exact Sync.
 - split;[rewrite E;exact (previous3 _ _ _ T X)|].
   exact (meet_third n N k' i' t' l R' rs' y' c j w (reenter3 _ _ B)
     ltac:(intro Q;rewrite Q in D;discriminate) W J V A L U).
Qed.
End lin3e237_next.

Module lin3e238_merge.
Import lin3r_rules lin3r_round lin3b1_jump lin3e9_inv lin3e20_asc lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e229_facts
 lin3e230_cross lin3e230_loop lin3e236_measure lin3e236_turns lin3e236_deposit lin3e236_back lin3e237_amount lin3e230_cost lin3e223_cycle
 lin3e224_rear lin3e237_meet lin3e238_guard lin3e238_cross lin3e238_down.
Local Open Scope nat_scope.
Definition at4 ka N k i t l Rt rs y h r dst :=
 let st:=triple ka i t rs y in let P:=upperP ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let d:=balanceAt ka j v in let u0:=last rs 0%Z in
 exists g gf u x Bs rho m s inc rho4 m4,
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka d (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka d st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) r (Z.of_N (deposit s m inc)) /\
 (rho4<LpN (even4 ka))%N /\ merged4 ka r rho4 m4 /\
 dst=down4 ka (ls (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs))
    (btoks [deposit s m inc])) rho4 m4 h Rt.
Theorem linked_merge ka N k i t l Rt rs y h r c :
 (3<=ka)%nat -> 4100<=h -> allows3 ka r ->
 balance3 ka (last rs 0%Z) (Z.of_nat (y-2))=r ->
 linked3 ka N k i t l (stored3 ka h Rt) rs y c ->
 exists dst, c -[tm]->+ dst /\ at4 ka N k i t l Rt rs y h r dst.
Proof.
 intros K H F B (g & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & M & Y & J & ->).
 pose proof (eq_trans (proj1 (proj2 J)) B) as G.
 rewrite G in J.
 destruct (descend3 ka r s (inc+m)%N _ h Rt
  (ls (relayLeft ka N (thrice fourMore k) (thrice nextEight i) (thrice twoExtra t) l) (btoks Bs))
  K (proj1 (proj1 M)) G F H) as (a & b & R & W & Run).
 eexists. split;[exact Run|]. exists g. exists gf,u,x,Bs,rho,m. exists s. exists inc,a,b.
 exact (conj E (conj C (conj L (conj T (conj M (conj Y (conj J (conj R (conj W eq_refl))))))))).
Qed.
End lin3e238_merge.

Module lin3e239_point.
Import lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3e20_asc lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e229_facts lin3e230_cross
 lin3e230_loop lin3e236_measure lin3e236_turns lin3e236_deposit lin3e213_contact lin3e238_guard lin3e238_cross lin3e239_band lin3e239_edge
 lin3e238_merge lin3e237_amount lin3e230_cost lin3e224_rear lin3e223_cycle lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition stopped4 ka N k i t l rs y h r tail dst :=
 let st:=triple ka i t rs y in let P:=upperP ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let d:=balanceAt ka j v in let u0:=last rs 0%Z in
 let q:=even4 ka in let D:=debt4 ka r h in let B:=mass4 ka r h in
 exists g gf u x Bs rho m s inc,
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka d (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka d st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) r (Z.of_N (deposit s m inc)) /\
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\ ready q D B /\
 dst=point q D B (ls (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs))
    (btoks [deposit s m inc])) tail.
Theorem stop4 ka N k i t l Rt rs y h r c tail :
 3<=ka -> allows3 ka r -> 4<=h -> (2*Z.of_nat h<=p4 (even4 ka))%Z ->
 tail=den Rt 0inf -> at4 ka N k i t l Rt rs y h r c ->
 exists dst, c -[tm]->* dst /\ stopped4 ka N k i t l rs y h r tail dst.
Proof.
 intros K F H V -> (g & gf & u & x & Bs & rho & m & s & inc & a & b &
  E & C & L & T & M & Y & J & A & U & ->).
 destruct (fourth_contact ka r a b h Rt
    (ls (ls (relayLeft ka N (thrice fourMore k) (thrice nextEight i) (thrice twoExtra t) l)
    (btoks Bs)) (btoks [deposit s m inc])) K F H V A U) as (Band & Ready & Run).
 eexists. split;[exact Run|]. exists g. exists gf,u,x,Bs,rho,m. exists s. exists inc.
 exact (conj E (conj C (conj L (conj T (conj M (conj Y (conj J (conj Band (conj Ready eq_refl))))))))).
Qed.
End lin3e239_point.

Module lin3e242_down.
Import lin3r_rules lin3r_round lin3e9_inv lin3e20_asc lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e229_facts lin3e230_cross
 lin3e230_loop lin3e236_measure lin3e236_turns lin3e236_deposit lin3e213_contact lin3e240_size lin3e221_loop lin3e223_cycle lin3e224_rear
 lin3e230_cost lin3e235_resume lin3e237_amount lin3e238_cross lin3e239_point lin3e239_edge lin3e239_band lin3e242_exit lin3e241_size lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition fell4 n N k i t l rs y h r g tail dst :=
 let ka:=level n in let st:=triple ka i t rs y in let P:=upperP ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let d:=balanceAt ka j v in let u0:=last rs 0%Z in
 let q:=even4 ka in let p:=depositSize n in let D:=debt4 ka r h in let B:=mass4 ka r h in
 exists a gf u x Bs rho m s inc,
 st=(rsOf st,bigSix ka,Some a,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka d (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka d st) a rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) r (Z.of_N (deposit s m inc)) /\
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 output4 q p D B g (ls (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs))
    (btoks [deposit s m inc])) tail dst.
Theorem fall4 n N k i t l rs y h r g tail c :
 (32*p4 (odd4 n)<=Z.of_nat g)%Z ->
 stopped4 (level n) N k i t l rs y h r (keep3 n g tail) c ->
 exists dst, c -[tm]->+ dst /\ fell4 n N k i t l rs y h r g tail dst.
Proof.
 intros H (a & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & M & Y & J & Band & Ready & ->).
 unfold keep3. rewrite (proj2 (proj2 (deposit_scale n))).
 match goal with |- context [point _ _ _ ?left _] =>
   destruct (through4 _ _ _ _ g left tail (fourth_scale n) H Band Ready) as (dst & Run & Z0) end.
 exists dst. split;[exact Run|]. exists a. exists gf,u,x,Bs,rho,m. exists s. exists inc.
 exact (conj E (conj C (conj L (conj T (conj M (conj Y (conj J (conj Band Z0)))))))).
Qed.
End lin3e242_down.

Module lin3e242_step.
Import lin3r_rules lin3b2_rle lin3e38_up lin3e39_inst lin3e223_place lin3e227_relay lin3e228_loop lin3e228_two lin3e230_fire lin3e236_fresh
 lin3e236_turns lin3e236_deposit lin3e236_back lin3e236_push lin3e216_room lin3e221_loop lin3e223_cycle lin3e237_amount lin3e238_cross lin3e239_edge
 lin3e239_band lin3e241_size lin3e197_span lin3e242_fall lin3e242_down lin3e227_above lin3e25_body lin3e235_link lin3e242_back lin3e237_affine
 lin3e237_cycle lin3e229_test lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma triple_length ka i t rs y :
 length (rsOf (triple ka i t rs y))=S (S (length rs)).
Proof.
 destruct (fresh_step ka (balanceAt ka i t) rs y) as (_ & A & B).
 destruct (after_two ka (nextEight i) (twoExtra t) _ A) as (_ & _ & _ & L & _).
 exact (eq_trans L (f_equal S B)).
Qed.
Theorem resume4 n N k i t l rs y h r g tail c j w :
 let ka:=level n in let b:=thrice fourMore k in
 let z:=thrice nextEight i in let v:=thrice twoExtra t in
 let st:=triple ka i t rs y in let rs':=after3 ka i t rs y in
 let q:=even4 ka in let p:=depositSize n in let D:=debt4 ka r h in let B:=mass4 ka r h in
 lin3e36_res.i0K ka+3<=2*b -> z+16=2*b+1 -> 2*fourMore b<=N ->
 lin3e228_loop.window ka z v j -> rs<>[] -> ready4 ka i t rs y ->
 passesU ka w (balanceAt ka z v) st -> Fin tail ->
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) ->
 fell4 n N k i t l rs y h r g tail c ->
 length rs'=S (S (length rs)) /\
 exists a y' g' Rt dst,
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 (Z.of_nat y'=credit4 q p D B /\ p4 (odd4 n)<=Z.of_nat y')%Z /\
 (Z.of_nat g'=rest4 q p D g /\ 16*p4 (odd4 n)<=Z.of_nat g')%Z /\
 savedRear y' (lin3e197_span.behind (odd4 n) g' tail)=den Rt 0inf /\
 synced ka (last rs' 0%Z) (Z.of_nat (N.to_nat a-2)) /\
 balance3 ka (last rs' 0%Z) (Z.of_nat (N.to_nat a-2))=(lam3*r+kap3K ka)%Z /\
 c -[tm]->+ dst /\
 Loop n N (fourMore b) (nextEight z) (twoExtra v) l Rt (freshL rs' (N.to_nat a)) dst.
Proof.
 intros ka b z v st rs' q p D B I J K W Ne H Pass R Sync
   (u0 & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & M & Y &
   (_ & _ & _ & S0a & Eq) & _ & y' & g' & A & U & ->).
 pose proof (proj1 (cycle_values ka i t rs y ltac:(unfold ka,level;lia) Ne H)) as X.
 change (last rs' 0%Z=next3 ka (last rs 0%Z)) in X.
 fold ka in E. fold st in E. unfold passesU in Pass. rewrite E in Pass. destruct Pass as (_ & Limit & _). rewrite <-E in Limit.
 destruct (deposit_room n _ _ _ _ _ _ (proj1 M) Limit) as (Gate & _ & Cap).
 destruct H as (_ & _ & _ & HA & F).
 set (a:=deposit s m inc) in *.
 assert (Y0:2<=y').
 { change (Z.of_nat y'=credit4 q p D B /\ p4 (odd4 n)<=Z.of_nat y')%Z in A.
   pose proof (compare_p4 1 (odd4 n) ltac:(unfold odd4;lia)) as Z0.
   change (4<=p4 (odd4 n))%Z in Z0. clear - Z0 A. lia. }
 assert (A0:(2<=a)%N) by (unfold a,deposit,bigToken;lia).
 destruct (return4 n N b z v l st u x Bs a y' g' tail j I J K W HA F C L T A0 Y0 Cap R)
   as (Rt & Rear & P).
 unfold resumed in P. cbv zeta in P. rewrite as_fresh in P.
 destruct P as (Len & _ & mid & dst & token & _ & Run & Walk & Loop0).
 split;[exact (eq_trans Len (triple_length _ _ _ _ _))|].
 exists a. exists y',g',Rt,dst. split;[exact Gate|]. split;[exact A|]. split;[exact U|].
 split;[exact Rear|]. rewrite X.
 replace (Z.of_nat (N.to_nat a-2)) with (Z.of_N a-2)%Z by lia.
 exact (conj S0a (conj (Eq Sync) (conj (progress_trans _ _ _ _ Run Walk) Loop0))).
Qed.
End lin3e242_step.

Module lin3e243_return.
Import lin3r_rules lin3e20_zone lin3e30_carry lin3e39_link lin3e39_inst lin3e223_place lin3e227_relay lin3e230_fire lin3e230_loop lin3e236_fresh
 lin3e236_turns lin3e236_deposit lin3e236_back lin3e236_push lin3e237_affine lin3e237_amount lin3e221_loop lin3e237_meet lin3e237_cycle lin3e242_step
 lin3e229_test lin3e236_stack lin3e243_walk lin3e223_cycle lin3e228_loop lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition carries3 ka r z z' :=
 forall X:N, AscV (front3 ka) (Z.of_N X) r z X z'.
Theorem carry_return n N k i t l rs y r c j w z z' Rt :
 let ka:=level n in let b:=thrice fourMore k in
 let u:=thrice nextEight i in let v:=thrice twoExtra t in
 let st:=triple ka i t rs y in let rs':=after3 ka i t rs y in
 lin3e36_res.i0K ka+3<=2*b -> u+16=2*b+1 -> 2*fourMore b<=N ->
 window ka u v j -> rs<>[] -> ready4 ka i t rs y ->
 passesU ka w (balanceAt ka u v) st ->
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) ->
 balance3 ka (last rs 0%Z) (Z.of_nat (y-2))=r ->
 carries3 ka r z z' ->
 linked3 ka N k i t l (runsZ (front3 ka) z Rt) rs y c ->
 length rs'=S (S (length rs)) /\
 exists a dst,
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 synced ka (last rs' 0%Z) (Z.of_nat (N.to_nat a-2)) /\
 balance3 ka (last rs' 0%Z) (Z.of_nat (N.to_nat a-2))=scG lam3 (kap3K ka) r /\
 c -[tm]->+ dst /\
 Loop n N (fourMore b) (nextEight u) (twoExtra v) l
   (runsZ (front3 ka) z' Rt) (freshL rs' (N.to_nat a)) dst.
Proof.
 intros ka b u v st rs' I J K W Ne H Pass Sync Bal Asc
   (g & gf & p & x & Bs & rho & m & s & inc & E & C & L & T & M & Y &
   (_ & D & _ & S0a & Eq) & ->).
 pose proof (proj1 (cycle_values ka i t rs y ltac:(unfold ka,level;lia) Ne H)) as X.
 change (last rs' 0%Z=next3 ka (last rs 0%Z)) in X.
 fold ka in E. fold st in E. unfold passesU in Pass. rewrite E in Pass.
 destruct Pass as (_ & Limit & _). rewrite <-E in Limit.
 destruct (deposit_room n _ _ _ _ _ _ (proj1 M) Limit) as (Gate & _ & Cap).
 destruct H as (_ & _ & _ & HA & F).
 set (a:=deposit s m inc) in *.
 pose proof (eq_trans D Bal) as G. rewrite G in Eq.
 destruct (climb_walk (front3 ka) (relayLeft ka N b u v l) Bs s (inc+m)%N _ r z a z' Rt
    T (proj1 (proj1 M)) G (Asc a)) as (extra & a0 & R0 & B & A & Rear & P).
 destruct (stacked_loop n N b u v l st p x Bs a (runsZ (front3 ka) z' Rt) j
    extra a0 R0 I J K W HA F C L T B A Rear Cap) as
    (Len & _ & mid & dst & token & _ & Run & Walk & Loop0).
 rewrite as_fresh in Len,Loop0.
 split;[exact (eq_trans Len (triple_length _ _ _ _ _))|].
 exists a,dst. split;[exact Gate|]. rewrite X.
 replace (Z.of_nat (N.to_nat a-2)) with (Z.of_N a-2)%Z by (unfold a,deposit,bigToken;lia).
 exact (conj S0a (conj (Eq Sync)
    (conj (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Run Walk)) Loop0))).
Qed.
End lin3e243_return.

Module lin3e243_cycle.
Import lin3r_rules lin3e20_zone lin3e39_link lin3e39_inst lin3e227_relay lin3e230_fire lin3e236_fresh lin3e236_turns lin3e236_deposit lin3e236_push
 lin3e237_affine lin3e237_amount lin3e221_loop lin3e237_meet lin3e237_next lin3e223_cycle lin3e228_loop lin3e243_return lin3e228_two lin3e229_window
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ThirdLoop n N k i t m l Rt r z c :=
 let ka:=level n in
 exists rs a, length rs=m /\ rs<>[] /\
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 synced ka (last rs 0%Z) (Z.of_nat (N.to_nat a-2)) /\
 balance3 ka (last rs 0%Z) (Z.of_nat (N.to_nat a-2))=r /\
 Loop n N k i t l (runsZ (front3 ka) z Rt) (freshL rs (N.to_nat a)) c.
Theorem third_step n N k i t m l Rt r z z' c j w :
 let ka:=level n in
 lifts ka w -> 2*fourth fourMore k<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S m)<=17*j -> carries3 ka r z z' ->
 ThirdLoop n N k i t m l Rt r z c ->
 exists dst, c -[tm]->+ dst /\
 ThirdLoop n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t)
   (S (S m)) l Rt (scG lam3 (kap3K ka) r) z' dst.
Proof.
 intros ka W J V A L Asc (rs & a & Len & Ne & B & Sync & Bal & U).
 pose proof (proj2 U) as (I & _ & E & _).
 set (R:=runsZ (front3 ka) z Rt) in *.
 destruct (meet_third n N k i t l R rs (N.to_nat a) c j w (reenter3 _ _ B)
    Ne W (Nat.le_trans (2*thrice fourMore k) (2*fourth fourMore k) _ ltac:(unfold fourth,fourMore;lia) J) V A
    ltac:(rewrite Len;exact L) U) as (_ & H & Pass & mid & P & Meet).
 pose proof (window_next _ _ _ _ V ltac:(lia)) as V1.
 pose proof (window_next _ _ _ _ V1 ltac:(lia)) as V2.
 pose proof (window_next _ _ _ _ V2 A) as V3.
 destruct (carry_return n N k i t l rs (N.to_nat a) r mid j w z z' Rt
    ltac:(clear - I;unfold thrice,twice,fourMore;lia)
    ltac:(clear - E;unfold thrice,twice,fourMore,nextEight;lia)
    J V3 Ne H Pass Sync Bal Asc Meet)
    as (D & b & dst & Y & T & G & Q & R0).
 exists dst. split;[exact (progress_trans _ _ _ _ P Q)|].
 exists (after3 ka i t rs (N.to_nat a)),b.
 split;[exact (eq_trans D (f_equal S (f_equal S Len)))|].
 split;[intro Z0;fold ka in D;rewrite Z0 in D;discriminate|].
 exact (conj Y (conj T (conj G R0))).
Qed.
End lin3e243_cycle.

Module lin3e244_move.
Import lin3r_round lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e9_inv lin3e27_merge lin3e30_carry lin3e34_tr lin3e38_up
 lin3e39_inst lin3e227_upper lin3e228_free lin3e236_deposit lin3e40_l3 lin3e238_cross lin3e38_lvl lin3e243_place lin3e243_return lin3e243_affine
 lin3e243_range lin3e244_cap lin3e38_inv lin3e40_chk.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition advance3 ka d (st:lst) : lst :=
 let '(rs,G,a,b):=st in let P:=front3 ka in
 let l:=newLv (KR P) d rs in let x:=last l 0 in
 match a with
 | None => (l,topSix ka,Some (Z.to_N (gz G+4*x-KR P-tollL P)),b)
 | Some g =>
   let A:=128*4^Z.of_nat P in let q:=even4 ka in
   (removelast l,Z.to_N ((A+1)*x+OGc (S P) (KR P) true),None,
      Some (Z.to_N (Z.of_N g-4-(A*x+PEc (S P) (KR P) true-psi (FE q tE) 0)-Z.of_nat (cOv q))))
 end.
Lemma open_zone ka d st X :
 hasSpace st -> capS lam3 (kap3K ka) (M3K ka) d (rsOf st) ->
 upP (front3 ka) lam3 (kap3K ka) (M3K ka) (fun _ _ _ => None) 0 0 0
 (Z.of_N X) d (Some st) []=Some (X,advance3 ka d st,[]).
Proof.
 intros H C. assert (E:capSb lam3 (kap3K ka) (M3K ka) d (rsOf st)=true)
   by (apply Z.leb_le;exact C).
 destruct st as [[[rs G] [g|]] [b|]];[contradiction|..].
 all: change (capSb lam3 (kap3K ka) (M3K ka) d rs=true) in E;
   unfold upP,upL;cbv zeta;rewrite E,N2Z.id;reflexivity.
Qed.
Theorem next_zone ka r h n st :
 let d:=shift3 ka n r in let st':=advance3 ka d st in
 (3<=ka)%nat -> series3 ka r h -> (S n<=h)%nat -> (length (rsOf st)+n<=h)%nat ->
 aligned3 ka d st -> hasSpace st ->
 aligned3 ka (shift3 ka (S n) r) st' /\
 carries3 ka d (zone3 ka st) (zone3 ka st').
Proof.
 intros d st' K F J L A H.
 pose proof (lvg3_K ka K) as V. change (PL ka 2) with (front3 ka) in V.
 pose proof (series_cap ka r h n (rsOf st) F L) as C.
 assert (U:forall X:N,
   AscV (front3 ka) (Z.of_N X) d (zone3 ka st) X (zone3 ka st') /\
   pre3 ka st' /\ match rsOf st' with []=>True | x::_=>x=d end).
 { intro X. exact (upPG_ok _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => None) 0 0 0
      V ltac:(intros;discriminate) _ _ _ _ _ _ _
      (open_zone ka d st X H C) A). }
 destruct (U 0%N) as (_ & B & M).
 split;[exact (align3 ka d st' (F _ J) B M)|intro X;exact (proj1 (U X))].
Qed.
End lin3e244_move.

Module lin3e244_loop.
Import lin3r_rules lin3e8_arith lin3e11_inv lin3e34_tr lin3e38_up lin3e227_relay lin3e228_free lin3e236_push lin3e221_loop lin3e243_place
 lin3e223_cycle lin3e228_loop lin3e243_affine lin3e229_window lin3e243_range lin3e243_cycle lin3e244_cap lin3e244_move.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition Stack3 n N k i t m l Rt r h u st c :=
 let ka:=level n in let d:=shift3 ka u r in
 series3 ka r h /\ aligned3 ka d st /\
 ThirdLoop n N k i t m l Rt d (zone3 ka st) c.
Theorem stack3_step n N k i t m l Rt r h u st c j w :
 let ka:=level n in let st':=advance3 ka (shift3 ka u r) st in
 lifts ka w -> 2*fourth fourMore k<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S m)<=17*j ->
 S u<=h -> length (rsOf st)+u<=h -> hasSpace st ->
 Stack3 n N k i t m l Rt r h u st c ->
 exists dst, c -[tm]->+ dst /\
 Stack3 n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t)
   (S (S m)) l Rt r h (S u) st' dst.
Proof.
 intros ka st' W J V A L D B H (F & P & Q).
 destruct (next_zone ka r h u st ltac:(unfold ka,level;lia) F D B P H)
    as (I & C).
 destruct (third_step n N k i t m l Rt _ _ _ c j w W J V A L C Q)
    as (dst & T & R).
 exists dst. exact (conj T (conj F (conj I R))).
Qed.
Definition twoZones ka r u st :=
 advance3 ka (shift3 ka (S u) r) (advance3 ka (shift3 ka u r) st).
Definition waiting (st:lst) :=
 match st with (_,_,Some _,None)=>True | _=>False end.
Definition full3 (st:lst) :=
 match st with (_,_,Some _,Some _)=>True | _=>False end.
Lemma two_shapes ka r u st : waiting st ->
 let st':=advance3 ka (shift3 ka u r) st in
 let st'':=twoZones ka r u st in
 hasSpace st /\ hasSpace st' /\ length (rsOf st')=length (rsOf st) /\
 full3 st'' /\ length (rsOf st'')=S (length (rsOf st)).
Proof.
 destruct st as [[[rs G] [g|]] [b|]];intro H;try contradiction.
 cbv zeta. unfold twoZones,advance3. cbn [hasSpace full3 rsOf fst].
 unfold newLv. rewrite !trR_length,!map_length,removelast_length,trR_length,map_length.
 cbn. auto.
Qed.
End lin3e244_loop.

Module lin3e244_five.
Import lin3e38_up lin3e243_place lin3e243_affine lin3e243_range lin3e244_cap lin3e244_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma seed3 ka r h y : 2<=h -> series3 ka r h ->
 let st:=post3 ka (shift3 ka 1 r) y in
 pre3 ka st -> waiting st /\ length (rsOf st)=1 /\ aligned3 ka (shift3 ka 2 r) st.
Proof.
 intros D F st H. split;[exact I|]. split;[reflexivity|].
 exact (align3 ka (shift3 ka 1 r) st (F 2 D) H eq_refl).
Qed.
Definition both3 ka r y := twoZones ka r 2 (post3 ka (shift3 ka 1 r) y).
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e228_loop.Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU
 lin3e230_fire.third lin3e236_push.after3 lin3e236_fresh.freshL lin3e236_turns.ready4 lin3e238_guard.allows3 lin3e237_amount.budget3
 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4 lin3e221_start.count5 lin3e241_size.odd4 pre3 post3 lin3e243_cycle.ThirdLoop
 lin3e244_move.advance3 twoZones.
End lin3e244_five.

Module lin3e244_two.
Import lin3r_rules lin3e38_up lin3e227_relay lin3e236_turns lin3e236_push lin3e224_class lin3e221_loop lin3e223_cycle lin3e228_loop lin3e243_affine
 lin3e228_two lin3e229_window lin3e221_next lin3e224_margin lin3e244_move lin3e244_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition eight f x := fourth f (fourth f x).
Lemma zone_window ka i t j :
 window ka i t (4+j) -> 2<=j ->
 window ka (fourth nextEight i) (fourth twoExtra t) j.
Proof.
 unfold window,fourth,thrice,twice,nextEight,twoExtra,largeExp,margin,smallIndex. lia.
Qed.
Theorem stack3_two n N k i t m l Rt r h u st c j w :
 let ka:=level n in let st':=twoZones ka r u st in
 lifts ka w -> 2*eight fourMore k<=N -> window ka i t (7+j) ->
 2<=j -> 4+m<=17*j ->
 2+u<=h -> S (length (rsOf st)+u)<=h -> waiting st ->
 Stack3 n N k i t m l Rt r h u st c ->
 full3 st' /\ length (rsOf st')=S (length (rsOf st)) /\
 exists dst, c -[tm]->+ dst /\
 Stack3 n N (eight fourMore k) (eight nextEight i) (eight twoExtra t)
   (4+m) l Rt r h (2+u) st' dst.
Proof.
 intros ka st' W J V A L D B H U.
 destruct (two_shapes ka r u st H) as (S1 & S2 & Len & F & T).
 split;[exact F|]. split;[exact T|].
 pose proof (zone_window ka i t (3+j) V ltac:(lia)) as V2.
 destruct (stack3_step n N k i t m l Rt r h u st c (4+j) w W
    ltac:(unfold eight,fourth,thrice,twice,fourMore in *;lia) V
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) S1 U)
    as (mid & P & R).
 destruct (stack3_step n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t) (S (S m)) l Rt r h (S u)
    (advance3 ka (shift3 ka u r) st) mid j w W J V2 A L D
    ltac:(rewrite Len;lia) S2 R) as (dst & Q & M).
 exists dst. exact (conj (progress_trans _ _ _ _ P Q) M).
Qed.
End lin3e244_two.

Module lin3e245_price.
Import lin3e244_move lin3e244_loop lin3e245_window lin3e245_last lin3e245_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma two_price3 ka k r s u st : 3<=ka -> lifts3 ka k -> waiting st ->
 let st1:=advance3 ka r st in let st2:=advance3 ka s st1 in
 let b:=frontLast ka r st in let c:=frontLast ka s st1 in let d:=frontLast ka u st2 in
 bounded3 ka b -> bounded3 ka c -> bounded3 ka d -> (b<=d)%Z ->
 passes3 ka k u st2.
Proof.
 destruct st as [[[rs G] [g|]] [a|]]; intros K W T;try contradiction.
 intros st1 st2 b c d B C D L.
 exact (test3 ka k b c d _ K W B C D L
    (priced3 _ _ _ K (proj1 (proj2 B)) (proj1 (proj2 C)))).
Qed.
End lin3e245_price.

Module lin3e245_guard.
Import lin3e38_up lin3e236_deposit lin3e241_size lin3e42_fast lin3e221_loop lin3e243_place lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move
 lin3e244_loop lin3e245_window lin3e245_last lin3e245_test lin3e230_cost lin3e245_price lin3e245_fund lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque front3 lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e227_upper.tollL lin3r13_psi.psi newLv lin3e238_cross.topSix
 lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
Lemma priced3_funds n y a b c :
 let ka:=level n in let st:=post3 ka a y in
 p4 (odd4 n)<=Z.of_nat y -> 0<=a -> bounded3 ka (frontLast ka b st) ->
 funded3 ka y (advance3 ka c (advance3 ka b st)).
Proof.
 intros ka st Y A X.
 destruct (cost_child (front3 ka) (regA_PL ka 2 ltac:(unfold ka,level;lia))) as (D0 & D1 & _).
 exact (conj D0 (conj D1 (frozen3_room n y a (frontLast ka b st) Y A X))).
Qed.
Theorem front_guards n r h u a y k :
 let ka:=level n in let st:=post3 ka a y in let q:=twoZones ka r u st in
 let d:=shift3 ka (2+u) r in
 (4+u<=h)%nat -> series3 ka r h -> lifts3 ka k -> 0<=a ->
 p4 (odd4 n)<=Z.of_nat y ->
 aligned3 ka (shift3 ka u r) st ->
 passes3 ka k d q /\ funded3 ka y q.
Proof.
 intros ka st q d L F W A Y U.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 set (b:=shift3 ka u r) in *. set (c:=shift3 ka (S u) r).
 set (s:=advance3 ka b st).
 assert (D:length (rsOf st)=1%nat) by reflexivity.
 destruct (two_shapes ka r u st I) as (H & J & Len & _ & T).
 fold b c s in Len,J. fold q in T.
 destruct (next_zone ka r h u st K F ltac:(lia) ltac:(lia) U H) as (V & _).
 fold b s c in V.
 destruct (next_zone ka r h (S u) s K F ltac:(lia) ltac:(lia) V J) as (M & _).
 change (aligned3 ka d q) in M.
 pose proof (series_cap ka r h u (rsOf st) F ltac:(lia)) as B.
 pose proof (series_cap ka r h (S u) (rsOf s) F ltac:(lia)) as C.
 pose proof (series_cap ka r h (2+u) (rsOf q) F ltac:(lia)) as E.
 pose proof (proj1 (front_last ka b st K U B)) as X.
 pose proof (proj1 (front_last ka c s K V C)) as Z0.
 pose proof (proj1 (front_last ka d q K M E)) as R.
 split.
 - refine (two_price3 ka k b c d st K W I X Z0 R _).
   exact (Z.le_trans _ _ _
     (rising3 ka b c st s K U B V C eq_refl (or_introl Len))
     (rising3 ka c d s q K V C M E eq_refl (or_intror (eq_trans T (f_equal S (eq_sym Len)))))).
 - exact (priced3_funds n y a b c Y A X).
Qed.
End lin3e245_guard.

Module lin3e245_meet.
Import lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3e20_asc lin3e20_zone lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e229_facts
 lin3e230_cross lin3e230_loop lin3e236_measure lin3e236_turns lin3e236_deposit lin3e237_amount lin3e238_cross lin3e237_meet lin3e243_place
 lin3e223_cycle lin3e224_rear lin3e244_cap lin3e245_last lin3e245_test lin3e230_cost lin3e230_enter lin3e245_cross lin3e245_fund lin3e245_fire.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition FourthAt ka N k i t l Rt rs y d z a dst :=
 let st:=triple ka i t rs y in let P:=upperP ka in let Q:=front3 ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let e:=balanceAt ka j v in let u0:=last rs 0%Z in
 exists g gf u x Bs rho m s inc h hf Bs' rho' m' s' inc',
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka e (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka e st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) d (Z.of_N (deposit s m inc)) /\
 z=(rsOf z,topSix ka,Some h,Some hf) /\
 labels3 ka d (rsOf z) s (inc+m)%N Bs' /\ ge2 Bs' /\
 measured4 ka (frontLast ka d z) h rho' m' s' inc' /\
 (Z.of_nat a<=2*thirdGap Q hf)%Z /\
 dst=upAt (Pnx Q)
   (ls (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs)) (btoks Bs'))
   s' (inc'+m')%N (Z.to_N (thirdGap Q hf)) (den Rt 0inf).
Theorem fourth_meet ka N k i t l Rt rs y d z a w c :
 3<=ka -> aligned3 ka d z -> fits3 ka d z -> passes3 ka w d z -> funded3 ka a z ->
 balance3 ka (last rs 0%Z) (Z.of_nat (y-2))=d ->
 linked3 ka N k i t l (runsZ (front3 ka) (zone3 ka z) Rt) rs y c ->
 exists dst, c -[tm]->+ dst /\ FourthAt ka N k i t l Rt rs y d z a dst.
Proof.
 intros K H C P F B (g & gf & u & x & Bs & rho & m & s & inc & E & J & L & T & M & Y & D & ->).
 pose proof (eq_trans (proj1 (proj2 D)) B) as G. rewrite G in D.
 destruct z as [[[ss b] [h|]] [hf|]];try contradiction.
 assert (U:b=topSix ka) by exact (proj1 (proj2 (proj1 H))). subst b.
 destruct (fire_measured4 ka w d ss h hf s (inc+m)%N _ a K (proj1 (proj1 M)) G H C P F)
   as (Bs' & rho' & m' & s' & inc' & L' & T' & M' & Y' & Run).
 specialize (Run (ls (relayLeft ka N (thrice fourMore k) (thrice nextEight i)
   (thrice twoExtra t) l) (btoks Bs)) Rt).
 eexists. split;[exact Run|].
 exists g,gf,u,x. exists Bs,rho,m,s,inc. exists h,hf,Bs',rho'. exists m',s',inc'.
 split;[exact E|]. split;[exact J|]. split;[exact L|]. split;[exact T|].
 split;[exact M|]. split;[exact Y|]. split;[exact D|]. split;[reflexivity|].
 exact (conj L' (conj T' (conj M' (conj Y' eq_refl)))).
Qed.
End lin3e245_meet.

Module lin3e245_rise.
Import lin3r_rules lin3e38_up lin3e227_relay lin3e236_turns lin3e237_affine lin3e221_loop lin3e237_meet lin3e237_next lin3e229_test lin3e223_cycle
 lin3e228_loop lin3e243_affine lin3e229_window lin3e244_cap lin3e244_loop lin3e245_test lin3e245_fund lin3e245_meet.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition rise4 ka N k i t m l Rt d z a w dst :=
 exists rs y,
 let st:=triple ka i t rs y in
 length rs=m /\ rs<>[] /\ ready4 ka i t rs y /\
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) /\
 passesU ka w (balanceAt ka (thrice nextEight i) (thrice twoExtra t)) st /\
 FourthAt ka N k i t l Rt rs y d z a dst.
Theorem fourth_rise n N k i t m l Rt r h u z a c j w w' :
 let ka:=level n in let d:=shift3 ka u r in
 lifts ka w -> 2*thrice fourMore k<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S m)<=17*j -> length (rsOf z)+u<=h ->
 passes3 ka w' d z -> funded3 ka a z ->
 Stack3 n N k i t m l Rt r h u z c ->
 exists dst, c -[tm]->+ dst /\ rise4 ka N k i t m l Rt d z a w dst.
Proof.
 intros ka d W J V A L R Pass Fund
   (F & P & rs & b & Len & Ne & B & Sync & Bal & U).
 destruct (meet_third n N k i t l _ rs (N.to_nat b) c j w (reenter3 _ _ B)
    Ne W J V A ltac:(rewrite Len;exact L) U) as (_ & H & Test & mid & Q & Meet).
 destruct (fourth_meet ka N k i t l Rt rs (N.to_nat b) d z a w' mid
   ltac:(unfold ka,level;lia) P (series_cap ka r h u _ F R) Pass Fund Bal Meet)
   as (dst & Run & Z0).
 exists dst. split;[exact (progress_trans _ _ _ _ Q Run)|].
 exists rs,(N.to_nat b). exact (conj Len (conj Ne (conj H (conj Sync (conj Test Z0))))).
Qed.
End lin3e245_rise.

Module lin3e245_path.
Import lin3r_rules lin3e38_up lin3e227_relay lin3e236_fresh lin3e236_turns lin3e236_push lin3e238_guard lin3e241_size lin3e221_loop lin3e243_place
 lin3e223_cycle lin3e228_loop lin3e243_return lin3e243_affine lin3e228_two lin3e229_window lin3e243_range lin3e243_cycle lin3e244_two lin3e244_five
 lin3e245_window lin3e245_guard lin3e245_rise lin3e239_band lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition twelve f x := eight f (fourth f x).
Theorem rise_path n N k i t m l Rt r h a c j w w' :
 let ka:=level n in let z:=both3 ka r a in
 lifts ka w -> lifts3 ka w' -> 2*thrice fourMore (twelve fourMore k)<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 6<=h -> series3 ka r h -> (p4 (odd4 n)<=Z.of_nat a)%Z ->
 ThirdLoop n N k i t m l Rt (shift3 ka 1 r) (zone3 ka (freshL [] a)) c ->
 exists dst, c -[tm]->+ dst /\
 rise4 ka N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t)
   (6+m) l Rt (shift3 ka 4 r) z a w dst.
Proof.
 intros ka z W W' J V A L D F Y H.
 set (b:=shift3 ka 1 r).
 set (st:=post3 ka b a).
 pose proof (initial_front n b a) as Step.
 assert (Guard:allows3 ka b) by exact (F 1 ltac:(lia)).
 assert (Act:carries3 ka b (zone3 ka (freshL [] a)) (zone3 ka st)).
 { intro X. exact (proj1 (Step X Y Guard)). }
 assert (K:2*twelve fourMore k<=N) by (unfold twelve,eight,fourth,thrice,twice,fourMore in J |- *;lia).
 assert (I:2*fourth fourMore k<=N) by (unfold twelve,eight,fourth,thrice,twice,fourMore in K |- *;lia).
 destruct (third_step n N k i t m l Rt b _ _ c (12+j) w W I V
    ltac:(lia) ltac:(lia) Act H) as (mid & Q & S0a).
 destruct (seed3 ka r h a ltac:(lia) F (proj2 (Step 0%N Y Guard))) as (T & Len & U).
 fold b st in T,Len,U.
 pose proof (zone_window ka i t (11+j) V ltac:(lia)) as V1.
 destruct (stack3_two n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t)
    (S (S m)) l Rt r h 2 st mid (4+j) w W K V1 ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(rewrite Len;lia) T (conj F (conj U S0a)))
    as (_ & M & mid' & P & O).
 pose proof (zone_window _ _ _ (7+j) V1 ltac:(lia)) as V2.
 pose proof (zone_window _ _ _ (3+j) V2 ltac:(lia)) as V3.
 destruct (front_guards n r h 2 b a w' D F W' (proj1 (allows_range _ _ Guard)) Y U)
    as (Pass & Fund).
 assert (Z0:length (rsOf z)=2) by exact (eq_trans M (f_equal S Len)).
 destruct (fourth_rise n N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t)
    (6+m) l Rt r h 4 z a mid' j w w' W J V3 A L ltac:(rewrite Z0;lia) Pass Fund O)
    as (dst & Run & R).
 exists dst. exact (conj (progress_trans _ _ _ _ Q (progress_trans _ _ _ _ P Run)) R).
Qed.
End lin3e245_path.

Module lin3e246_middle.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e20_zone lin3e38_lvk lin3e236_deposit lin3e238_cross lin3e213_train lin3e42_fast lin3e230_cost
 lin3e245_cross lin3e245_fire lin3e38_lvl lin3e229_hit lin3e232_high lin3e233_middle lin3e93_sweep.
Local Open Scope Z_scope.
Theorem child_middle ka x g rho m s inc gf :
 let P:=front3 ka in let q:=fourthSize ka in
 (3<=ka)%nat -> fired4 ka x g rho m s inc ->
 0<=hitValue P x (Z.of_N g) -> 4*hitValue P x (Z.of_N g)<=p4 (even4 ka) ->
 0<=thirdGap P gf -> 2*thirdGap P gf<p4 q ->
 middle q (atOdd q s (Z.to_N (thirdGap P gf))) /\ Z.of_N (Z.to_N (thirdGap P gf))<psi (FO q tE) s.
Proof.
 intros P q K (_ & _ & E & _) A B D F.
 pose proof (proj1 (proj1 (regA_PL ka 2 K))) as R. change (PL ka 2) with (front3 ka) in R. fold P in R.
 pose proof (high_region P (height3 ka x-(Z.of_N g-4)) ltac:(lia) B) as T.
 pose proof (high_ceiling P (height3 ka x-(Z.of_N g-4)) A) as U.
 fold P q in E. rewrite <- E in T,U. unfold P in T,U. fold (fourthSize ka) in T,U. fold q in T,U.
 assert (Q:(5<=q)%nat) by (unfold q,fourthSize,Pnx;fold P;lia).
 pose proof (lin3e38_lvk.p4_lin q Q) as V. rewrite <-p4_eq in V.
 unfold middle,atOdd. rewrite Z2N.id by exact D. rewrite fourS. clear - T U F Q V D. lia.
Qed.
End lin3e246_middle.

Module lin3e246_narrow.
Import lin3e34_tr lin3e236_deposit lin3e238_cross lin3e38_sz lin3e42_fast lin3e245_last lin3e38_lvl lin3e244_move lin3e244_loop lin3e245_test
 lin3e229_hit lin3e93_sweep.
Local Open Scope Z_scope.
Definition narrow3 ka u (st:lst) :=
 match st with (_,_,Some g,Some _) =>
 4*hitValue (front3 ka) (frontLast ka u st) (Z.of_N g)<=p4 (even4 ka)
 | _ =>False end.
Lemma small3 ka b c d :
 (3<=ka)%nat -> bounded3 ka b -> bounded3 ka c -> bounded3 ka d ->
 4*hitValue (front3 ka) d (hitCost (front3 ka) b c)<=p4 (even4 ka).
Proof.
 intros K (_ & B & _) (_ & C & _) (_ & _ & D).
 pose proof (proj1 (regA_PL ka 2 K)) as R. change (PL ka 2) with (front3 ka) in R.
 rewrite (hit_closed _ _ _ _ R),p4_eq.
 unfold even4,hitY. set (P:=front3 ka) in *.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 pose proof (A_big _ R) as A.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) D). nia.
Qed.
Lemma tight3 ka r s u st :
 (3<=ka)%nat -> waiting st ->
 let st1:=advance3 ka r st in let st2:=advance3 ka s st1 in
 let b:=frontLast ka r st in let c:=frontLast ka s st1 in let d:=frontLast ka u st2 in
 bounded3 ka b -> bounded3 ka c -> bounded3 ka d -> narrow3 ka u st2.
Proof.
 destruct st as [[[rs G] [g|]] [a|]]; intros K T;try contradiction.
 intros st1 st2 b c d B C D.
 pose proof (small3 _ _ _ _ K B C D) as M.
 rewrite <- (priced3 _ _ _ K (proj1 (proj2 B)) (proj1 (proj2 C))) in M. exact M.
Qed.
End lin3e246_narrow.

Module lin3e246_short.
Import lin3e34_tr lin3e38_up lin3e236_deposit lin3e238_guard lin3e239_band lin3e241_size lin3e221_loop lin3e230_cost lin3e230_tight lin3e245_fire
 lin3e245_last lin3e243_affine lin3e243_place lin3e243_range lin3e244_cap lin3e244_move lin3e244_loop lin3e246_frozen lin3e246_narrow lin3e93_sweep.
Local Open Scope Z_scope.
Definition short4 ka (st:lst) :=
 match st with (_,_,_,Some gf) => 2*thirdGap (front3 ka) gf<p4 (fourthSize ka)
 | _ => False end.
Local Opaque front3 lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e227_upper.tollL lin3r13_psi.psi newLv lin3e238_cross.topSix thirdGap.
Lemma low_funds n y a b c :
 let ka:=level n in let st:=post3 ka a y in
 Z.of_nat y<=10*p4 (odd4 n) -> allows3 ka a -> bounded3 ka (frontLast ka b st) ->
 short4 ka (advance3 ka c (advance3 ka b st)).
Proof.
 intros ka st Y F (_ & X & _).
 pose proof (frozen_upper3 ka y a _ ltac:(unfold ka,level;lia) (proj2 (allows_range _ _ F)) X) as H.
 pose proof (separate4 n) as T. cbv zeta in H,T. fold ka in T.
 change (2*thirdGap (front3 ka) (frozen (front3 ka) y a (frontLast ka b st))<p4 (fourthSize ka)).
 clear - H T Y. lia.
Qed.
Theorem short_guards n r h u a y :
 let ka:=level n in let st:=post3 ka a y in let q:=twoZones ka r u st in
 let d:=shift3 ka (2+u) r in
 (4+u<=h)%nat -> series3 ka r h -> allows3 ka a ->
 Z.of_nat y<=10*p4 (odd4 n) ->
 aligned3 ka (shift3 ka u r) st ->
 narrow3 ka d q /\ short4 ka q.
Proof.
 intros ka st q d L F A Y U.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 set (b:=shift3 ka u r) in *. set (c:=shift3 ka (S u) r).
 set (s:=advance3 ka b st).
 assert (D:length (rsOf st)=1%nat) by reflexivity.
 destruct (two_shapes ka r u st I) as (H & J & Len & _ & T).
 fold b c s in Len,J. fold q in T.
 destruct (next_zone ka r h u st K F ltac:(lia) ltac:(lia) U H) as (V & _).
 fold b s c in V.
 destruct (next_zone ka r h (S u) s K F ltac:(lia) ltac:(lia) V J) as (M & _).
 change (aligned3 ka d q) in M.
 pose proof (series_cap ka r h u (rsOf st) F ltac:(lia)) as B.
 pose proof (series_cap ka r h (S u) (rsOf s) F ltac:(lia)) as C.
 pose proof (series_cap ka r h (2+u) (rsOf q) F ltac:(lia)) as E.
 pose proof (proj1 (front_last ka b st K U B)) as X.
 pose proof (proj1 (front_last ka c s K V C)) as Z0.
 pose proof (proj1 (front_last ka d q K M E)) as R.
 split.
 - exact (tight3 ka b c d st K I X Z0 R).
 - exact (low_funds n y a b c Y A X).
Qed.
End lin3e246_short.

Module lin3e246_phase.
Import lin3e9_inv lin3e20_asc lin3e20_zone lin3e38_up lin3e223_place lin3e224_cross lin3e227_relay lin3e229_facts lin3e230_cross lin3e230_loop
 lin3e236_measure lin3e236_turns lin3e236_deposit lin3e238_cross lin3e230_cost lin3e245_fire lin3e245_last lin3e245_test lin3e233_middle
 lin3e245_cross lin3e245_meet lin3e246_narrow lin3e246_middle lin3e246_short lin3e237_amount lin3e232_odd lin3r_rules lin3r_round lin3t_round
 lin3b1_jump lin3b2_rle lin3e190_merge lin3e194_cut lin3e223_cycle lin3e224_rear.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition FourthPhase ka N k i t l rs y d z a (stage:side -> BinNums.N -> BinNums.N -> BinNums.N -> Prop) :=
 let st:=triple ka i t rs y in let P:=upperP ka in let Q:=front3 ka in
 let j:=thrice nextEight i in let v:=thrice twoExtra t in
 let e:=balanceAt ka j v in let u0:=last rs 0%Z in
 exists g gf u x Bs rho m s inc h hf Bs' rho' m' s' inc',
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight j) (twoExtra v) u x /\
 labelsU ka e (rsOf st) u x Bs /\ ge2 Bs /\
 measured ka (highLast ka e st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 amounts3 ka u0 (Z.of_nat (y-2)) d (Z.of_N (deposit s m inc)) /\
 z=(rsOf z,topSix ka,Some h,Some hf) /\
 labels3 ka d (rsOf z) s (inc+m)%N Bs' /\ ge2 Bs' /\
 measured4 ka (frontLast ka d z) h rho' m' s' inc' /\
 (Z.of_nat a<=2*thirdGap Q hf)%Z /\
 stage
   (ls (ls (relayLeft ka N (thrice fourMore k) j v l) (btoks Bs)) (btoks Bs'))
   s' (inc'+m')%N (Z.to_N (thirdGap Q hf)).
Definition stoppedOdd q r dst l s m G :=
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 oddHit q j h (shortOdd q s G) /\ lin3e233_middle.middle q (atOdd q s G) /\
 dst=scene F j l (B-(cellsFN F j+h)) h r.
Theorem fourth_stop ka N k i t l Rt rs y d z a w c :
 3<=ka -> passes3 ka w d z -> narrow3 ka d z -> short4 ka z ->
 FourthAt ka N k i t l Rt rs y d z a c ->
 exists dst, c -[tm]->* dst /\
 FourthPhase ka N k i t l rs y d z a (stoppedOdd (fourthSize ka) (den Rt 0inf) dst).
Proof.
 intros K P A H (g & gf & u & x & Bs & rho & m & s & inc & h & hf & Bs' &
    rho' & m' & s' & inc' & E & J & L & T & M & Y & D & Z0 & L' & T' & M' & Y' & ->).
 destruct z as [[[ss b] oa] ob]. cbn [rsOf fst] in Z0. injection Z0 as -> -> ->.
 destruct P as (U & _).
 destruct (child_middle ka _ _ _ _ _ _ hf K (proj1 M') U A ltac:(clear - Y';lia) H)
    as (Range & B).
 destruct (stop_odd (Pnx (front3 ka)) s' (inc'+m')%N _ (proj1 (proj1 M')) B) as (C & Run).
 specialize (Run (ls (ls (relayLeft ka N (thrice fourMore k) (thrice nextEight i)
   (thrice twoExtra t) l) (btoks Bs)) (btoks Bs')) (den Rt 0inf)).
 eexists. split;[exact Run|].
 exists g,gf,u,x. exists Bs,rho,m,s,inc. exists h,hf,Bs',rho'. exists m',s',inc'.
 split;[exact E|]. split;[exact J|]. split;[exact L|]. split;[exact T|].
 split;[exact M|]. split;[exact Y|]. split;[exact D|]. split;[reflexivity|].
 split;[exact L'|]. split;[exact T'|]. split;[exact M'|]. split;[exact Y'|].
 exact (conj C (conj Range eq_refl)).
Qed.
End lin3e246_phase.

Module lin3e251_action.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e12_place lin3e20_asc lin3e20_zone lin3e30_carry lin3e42_fast
 lin3e243_walk lin3e38_sz lin3e230_enter lin3e245_fire lin3e223_place lin3e12_ret lin3e251_deposit lin3e9_ret lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition accepts4 ka s m G R R' :=
 forall l Bs, ge2 Bs ->
 exists extra a T, ge2 extra /\ (2<=a)%N /\
 gapsR extra ([S0]^^(N.to_nat (a-2)) *> den T 0inf) =
   [S0]^^(N.to_nat (bigToken s m-2)) *> den R' 0inf /\
 upAt (front4 ka) (ls l (btoks Bs)) s m G (den R 0inf) -[tm]->+
 Walk l (extra++Bs) a T.
Lemma upper_action ka s m G r z z' Rt :
 (s<=2*LpN (fourthSize ka))%N ->
 (Z.of_N G-Z.of_N (bOf (fourthSize ka) s)=r)%Z ->
 AscV (front4 ka) (Z.of_N (bigToken s m)) r z (bigToken s m) z' ->
 accepts4 ka s m G (runsZ (front4 ka) z Rt) (runsZ (front4 ka) z' Rt).
Proof.
 intros H E A l Bs B. exact (climb_walk (front4 ka) l Bs s m G r z _ z' Rt B H E A).
Qed.
Definition stored4 ka h Rt :=
 let P:=front4 ka in
 runsZ P [([(N.of_nat (6*Lp P+2)-2)%N],Some (N.of_nat h),None)] Rt.
Lemma place4 ka s m G e Rt :
 let P:=front4 ka in
 3<=ka -> (s<=2*LpN (fourthSize ka))%N ->
 P+5<=e -> (p4 e<=2*Z.of_N G)%Z ->
 exists h, (p4 e<=3*Z.of_nat h)%Z /\
 (Z.of_nat h=Z.of_N G-upperCost P s)%Z /\
 accepts4 ka s m G Rt (stored4 ka h Rt).
Proof.
 intros P K H D L.
 assert (Reg:RegSz P) by exact (proj2 (proj2 (regA_PL ka 2 K))).
 destruct (enough_upper P s (N.to_nat G) e Reg H D ltac:(lia)) as (M & J & A).
 rewrite N2Nat.id in A.
 eexists. split;[exact M|]. split;[lia|].
 intros l Bs B.
 destruct (end_run l _ _ _ _ _ _ _ _ _
   (End_place Bs P s m G _ Rt ltac:(pose proof (proj1 Reg);lia) A) B)
   as (Run & Ge & R).
 exists [bigToken s m],(N.of_nat (6*Lp P+2)),(trRuns (dtr P) (endRuns (N.of_nat (gapUpper P s (N.to_nat G))) Rt)).
 split;[constructor;[unfold bigToken;lia|constructor]|].
 exact (conj R (conj eq_refl Run)).
Qed.
End lin3e251_action.

Module lin3e251_guard.
Import lin3e9_unit lin3e9_inv lin3e34_tr lin3e38_up lin3e227_upper lin3e236_deposit lin3e238_cross lin3e241_size lin3e42_fast lin3e221_loop
 lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move lin3e244_loop lin3e245_window lin3e245_last lin3e245_test lin3e230_cost lin3e245_price
 lin3e245_fund lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition loaded3 ka rs a y : lst :=
 let P:=front3 ka in let G:=N.of_nat (y-2) in
 (rs,topSix ka,Some (Z.to_N (gz G+4*a-KR P-tollL P)),None).
Local Opaque front3 KR lin3e27_merge.PEc lin3m2_ahalf.cOv tollL lin3r13_psi.psi newLv topSix lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
Lemma loaded_funds n rs y a b c :
 let ka:=level n in let st:=loaded3 ka rs a y in
 p4 (odd4 n)<=Z.of_nat y -> 0<=a -> bounded3 ka (frontLast ka b st) ->
 funded3 ka y (advance3 ka c (advance3 ka b st)).
Proof.
 intros ka st Y A X.
 destruct (cost_child (front3 ka) (regA_PL ka 2 ltac:(unfold ka,level;lia))) as (D0 & D1 & _).
 exact (conj D0 (conj D1 (frozen3_room n y a (frontLast ka b st) Y A X))).
Qed.
Theorem loaded_guards n rs r h u a y k :
 let ka:=level n in let st:=loaded3 ka rs a y in let q:=twoZones ka r u st in
 let d:=shift3 ka (2+u) r in
 (3+length rs+u<=h)%nat -> series3 ka r h -> lifts3 ka k -> 0<=a ->
 p4 (odd4 n)<=Z.of_nat y ->
 aligned3 ka (shift3 ka u r) st ->
 passes3 ka k d q /\ funded3 ka y q.
Proof.
 intros ka st q d L F W A Y U.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 set (b:=shift3 ka u r) in *. set (c:=shift3 ka (S u) r).
 set (s:=advance3 ka b st).
 assert (D:length (rsOf st)=length rs) by reflexivity.
 destruct (two_shapes ka r u st I) as (H & J & Len & _ & T).
 fold b c s in Len,J. fold q in T.
 destruct (next_zone ka r h u st K F ltac:(lia) ltac:(lia) U H) as (V & _).
 fold b s c in V.
 destruct (next_zone ka r h (S u) s K F ltac:(lia) ltac:(lia) V J) as (M & _).
 change (aligned3 ka d q) in M.
 pose proof (series_cap ka r h u (rsOf st) F ltac:(lia)) as B.
 pose proof (series_cap ka r h (S u) (rsOf s) F ltac:(lia)) as C.
 pose proof (series_cap ka r h (2+u) (rsOf q) F ltac:(lia)) as E.
 pose proof (proj1 (front_last ka b st K U B)) as X.
 pose proof (proj1 (front_last ka c s K V C)) as Z0.
 pose proof (proj1 (front_last ka d q K M E)) as R.
 split.
 - refine (two_price3 ka k b c d st K W I X Z0 R _).
   exact (Z.le_trans _ _ _
     (rising3 ka b c st s K U B V C eq_refl (or_introl Len))
     (rising3 ka c d s q K V C M E eq_refl (or_intror (eq_trans T (f_equal S (eq_sym Len)))))).
 - exact (loaded_funds n rs y a b c Y A X).
Qed.
End lin3e251_guard.

Module lin3e251_loaded.
Import lin3e8_arith lin3e9_unit lin3e236_fresh lin3e236_deposit lin3e241_size lin3e221_loop lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move
 lin3e244_loop lin3e245_window lin3e245_last lin3e245_test lin3e245_fund lin3e251_guard lin3e38_up lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition start3 ka r u rs y := advance3 ka (shift3 ka u r) (freshL rs y).
Definition fill3 ka r u rs y := twoZones ka r (S u) (start3 ka r u rs y).
Lemma start3_length ka r u rs y :
 length (rsOf (start3 ka r u rs y))=S (length rs).
Proof.
 unfold start3,freshL,advance3. cbn [rsOf fst]. unfold newLv.
 rewrite trR_length,map_length. reflexivity.
Qed.
Lemma fill3_guards n rs r h u y k :
 let ka:=level n in let d:=shift3 ka u r in let st:=freshL rs y in
 let z:=fill3 ka r u rs y in let d':=shift3 ka (3+u) r in
 5+length rs+u<=h -> series3 ka r h -> lifts3 ka k ->
 (p4 (odd4 n)<=Z.of_nat y)%Z -> aligned3 ka d st ->
 passes3 ka k d' z /\ funded3 ka y z.
Proof.
 intros ka d st z d' L F W Y U.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (series_cap ka r h u rs F ltac:(lia)) as C.
 pose proof (proj1 (proj2 (proj1 (front_last ka d st K U C)))) as A.
 pose proof (proj1 (next_zone ka r h u st K F ltac:(lia)
   ltac:(change (length rs+u<=h);lia) U I)) as M.
 set (xs:=newLv (KR (front3 ka)) d rs).
 assert (Len:length xs=S (length rs)) by (unfold xs,newLv;rewrite trR_length,map_length;reflexivity).
 exact (loaded_guards n xs r h (S u) (frontLast ka d st) y k ltac:(lia) F W A Y M).
Qed.
End lin3e251_loaded.

Module lin3e251_resume.
Import lin3r_rules lin3b2_rle lin3s3_ret lin3e20_asc lin3e20_zone lin3e227_relay lin3e230_loop lin3e236_turns lin3e236_back lin3e237_affine
 lin3e238_cross lin3e241_size lin3e221_loop lin3e237_cycle lin3e242_step lin3e229_test lin3e236_stack lin3e243_place lin3e223_cycle lin3e228_loop
 lin3e243_affine lin3e243_range lin3e244_cap lin3e244_loop lin3e245_last lin3e245_test lin3e230_enter lin3e245_fire lin3e245_rise lin3e38_up
 lin3e236_deposit lin3e229_hit lin3e223_place lin3e251_deposit lin3e250_gaps lin3e250_reset lin3e9_ret lin3e9_inv lin3e236_push lin3e251_action
 lin3e230_cost lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition offers4 ka d z a Rt (post:N->list run->Prop) :=
 forall g gf rho m s inc,
 z=(rsOf z,topSix ka,Some g,Some gf) ->
 measured4 ka (frontLast ka d z) g rho m s inc ->
 (Z.of_nat a<=2*thirdGap (front3 ka) gf)%Z ->
 exists R, post (deposit s m inc) R /\
 accepts4 ka s (inc+m)%N (Z.to_N (thirdGap (front3 ka) gf)) Rt R.
Theorem resume_again n N k i t m l Rt r h j0 z a w w' c j post :
 let ka:=level n in let b:=thrice fourMore k in
 let u:=thrice nextEight i in let e:=thrice twoExtra t in
 let d:=shift3 ka j0 r in
 lin3e36_res.i0K ka+3<=2*b -> u+16=2*b+1 -> 2*fourMore b<=N ->
 window ka u e j -> S j0<=h -> length (rsOf z)+j0<=h -> series3 ka r h ->
 aligned3 ka d z -> passes3 ka w' d z -> offers4 ka d z a Rt post ->
 rise4 ka N k i t m l Rt d z a w c ->
 exists R a' dst, post a' R /\
 (p4 (fourthSize ka)<=2*Z.of_N (a'-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat a'))%Z /\
 c -[tm]->+ dst /\
 Stack3 n N (fourMore b) (nextEight u) (twoExtra e) (S (S m)) l R r h (S j0)
   (reset3 ka d (rsOf z) a') dst.
Proof.
 intros ka b u e d I J K W H Size F Al Test Act
   (rs & y & Len & Ne & Ready & Sync & Pass & g & gf & p & x & Bs & rho & m0 &
    s & inc & h0 & hf & Bs' & rho' & m' & s' & inc' & E & C & L & T & M & Y0 &
    (_ & D & _ & S0a & Eq) & Z0 & L' & T' & M' & Y' & ->).
 set (st:=triple ka i t rs y) in *.
 set (rs':=after3 ka i t rs y).
 pose proof (proj1 (cycle_values ka i t rs y ltac:(unfold ka,level;lia) Ne Ready)) as X.
 change (last rs' 0%Z=next3 ka (last rs 0%Z)) in X.
 fold ka st in E. unfold passesU in Pass. rewrite E in Pass.
 destruct Pass as (_ & Limit & _). rewrite <-E in Limit.
 destruct (deposit_room n _ _ _ _ _ _ (proj1 M) Limit) as (Gate & _ & Cap).
 destruct Ready as (_ & _ & _ & HA & Fit).
 set (a0:=deposit s m0 inc) in *.
 assert (Ka:3<=ka) by (unfold ka,level;lia).
 pose proof (series_cap ka r h j0 (rsOf z) F Size) as B.
 pose proof (Act h0 hf rho' m' s' inc' Z0 M' Y') as (R & Post & Take).
 set (a':=deposit s' m' inc') in *.
 assert (Price:(2*hitValue (front3 ka) (frontLast ka d z) (Z.of_N h0)<=5*4^Z.of_nat (even4 ka))%Z).
 { unfold passes3 in Test. rewrite Z0 in Test. rewrite Z0. exact (proj1 (proj2 Test)). }
 destruct (fourth_room n _ _ _ _ _ _ (proj1 M') Price) as (V & A1 & U).
 pose proof (proj1 (reset3_ok ka d z a' Ka Al B (F _ H) U)) as Next.
 set (z':=reset3 ka d (rsOf z) a').
 pose proof (gaps_reset3 ka d (rsOf z) s (inc+m0)%N Bs' a' R L') as Gap.
 destruct (Take (relayLeft ka N b u e l) (Bs'++Bs) ltac:(apply Forall_app;auto))
   as (extra & v & R0 & Ge & V0 & G0 & Path).
 unfold upAt in Path. rewrite btoks_app,ls_app3 in Path. rewrite app_assoc in Path.
 assert (GE:ge2 (extra++Bs')) by (apply Forall_app;auto).
 destruct (stacked_loop n N b u e l st p x Bs a0 (runsZ (front3 ka) (zone3 ka z') R) j
    (extra++Bs') v R0 I J K W HA Fit C L T GE V0
    ltac:(rewrite gapsR_app,G0;exact Gap) Cap) as
    (Len0 & _ & mid & dst & token & _ & Run & Walk & Loop0).
 rewrite as_fresh in Len0,Loop0.
 exists R,a',dst. split;[exact Post|]. split;[exact V|]. split;[exact A1|].
 split;[exact (progress_trans _ _ _ _ Path (progress_trans _ _ _ _ Run Walk))|].
 split;[exact F|]. split;[exact Next|].
 exists rs',a0. assert (Len':length rs'=S (S m)) by
   (rewrite <-Len; exact (eq_trans Len0 (triple_length _ _ _ _ _))).
 split;[exact Len'|]. split;[intro A;rewrite A in Len';discriminate|].
 split;[exact Gate|]. rewrite X.
 replace (Z.of_nat (N.to_nat a0-2)) with (Z.of_N a0-2)%Z by (unfold a0,deposit,bigToken;lia).
 exact (conj S0a (conj (Eq Sync) Loop0)).
Qed.
End lin3e251_resume.

Module lin3e251_rise.
Import lin3r_rules lin3e227_relay lin3e236_fresh lin3e236_turns lin3e236_push lin3e241_size lin3e221_loop lin3e223_cycle lin3e228_loop lin3e243_affine
 lin3e228_two lin3e229_window lin3e244_cap lin3e244_loop lin3e244_two lin3e245_window lin3e245_test lin3e245_rise lin3e245_path lin3e38_up
 lin3e251_loaded lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem rise_again n N k i t m l Rt r h u rs a c j w w' :
 let ka:=level n in let z:=fill3 ka r u rs a in
 lifts ka w -> lifts3 ka w' -> 2*thrice fourMore (twelve fourMore k)<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 5+length rs+u<=h -> (p4 (odd4 n)<=Z.of_nat a)%Z ->
 Stack3 n N k i t m l Rt r h u (freshL rs a) c ->
 aligned3 ka (shift3 ka (3+u) r) z /\ passes3 ka w' (shift3 ka (3+u) r) z /\
 length (rsOf z)=S (S (length rs)) /\
 exists dst, c -[tm]->+ dst /\
 rise4 ka N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t)
   (6+m) l Rt (shift3 ka (3+u) r) z a w dst.
Proof.
 intros ka z W W' J V A L D Y H.
 set (st:=start3 ka r u rs a).
 pose proof (proj1 H) as F.
 destruct (fill3_guards n rs r h u a w' D F W' Y (proj1 (proj2 H))) as (Pass & Fund).
 assert (K:2*twelve fourMore k<=N) by (unfold twelve,eight,fourth,thrice,twice,fourMore in J |- *;lia).
 assert (I:2*fourth fourMore k<=N) by (unfold twelve,eight,fourth,thrice,twice,fourMore in K |- *;lia).
 destruct (stack3_step n N k i t m l Rt r h u (freshL rs a) c (12+j) w W I V
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change (length rs+u<=h);lia)
   Logic.I H) as (mid & Q & S0a).
 assert (T:waiting st) by exact Logic.I.
 pose proof (start3_length ka r u rs a) as Len. fold st in Len.
 pose proof (zone_window ka i t (11+j) V ltac:(lia)) as V1.
 destruct (stack3_two n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t)
    (S (S m)) l Rt r h (S u) st mid (4+j) w W K V1 ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(rewrite Len;lia) T S0a)
    as (_ & M & mid' & P & O).
 pose proof (zone_window _ _ _ (7+j) V1 ltac:(lia)) as V2.
 pose proof (zone_window _ _ _ (3+j) V2 ltac:(lia)) as V3.
 assert (Z0:length (rsOf z)=S (S (length rs))) by exact (eq_trans M (f_equal S Len)).
 destruct (fourth_rise n N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t)
    (6+m) l Rt r h (3+u) z a mid' j w w' W J V3 A L ltac:(rewrite Z0;lia) Pass Fund O)
    as (dst & Run & R).
 split;[exact (proj1 (proj2 O))|]. split;[exact Pass|]. split;[exact Z0|].
 exists dst. exact (conj (progress_trans _ _ _ _ Q (progress_trans _ _ _ _ P Run)) R).
Qed.
End lin3e251_rise.

Module lin3e251_loop.
Import lin3r_rules lin3e8_arith lin3e9_unit lin3e11_inv lin3e227_relay lin3e236_fresh lin3e236_turns lin3e224_class lin3e241_size lin3e221_loop
 lin3e223_cycle lin3e228_loop lin3e243_affine lin3e228_two lin3e229_window lin3e221_next lin3e224_margin lin3e244_loop lin3e244_two lin3e245_window
 lin3e245_fire lin3e245_path lin3e38_up lin3e251_loaded lin3e251_rise lin3e236_deposit lin3e250_gaps lin3e236_push lin3e251_resume lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition sixteen f x := fourth f (twelve f x).
Definition rebuilt3 ka d z := removelast (newLv (KR (front3 ka)) d (rsOf z)).
Lemma reset_fresh3 ka d z a :
 reset3 ka d (rsOf z) a=freshL (rebuilt3 ka d z) (N.to_nat a).
Proof.
 unfold reset3,freshL,rebuilt3.
 replace (N.of_nat (N.to_nat a-2)) with (a-2)%N by lia. reflexivity.
Qed.
Lemma rebuilt3_len ka d z : length (rebuilt3 ka d z)=length (rsOf z).
Proof.
 unfold rebuilt3,newLv. rewrite removelast_length,trR_length,map_length. lia.
Qed.
Theorem block128 n N k i t m l Rt r h u rs a c j w w' post :
 let ka:=level n in let z:=fill3 ka r u rs a in let d:=shift3 ka (3+u) r in
 let rs':=rebuilt3 ka d z in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 ->
 lifts ka w -> lifts3 ka w' -> 2*sixteen fourMore k<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 5+length rs+u<=h -> (p4 (odd4 n)<=Z.of_nat a)%Z ->
 offers4 ka d z a Rt post ->
 Stack3 n N k i t m l Rt r h u (freshL rs a) c ->
 length rs'=2+length rs /\
 exists R a' dst, post a' R /\
 (p4 (fourthSize ka)<=2*Z.of_N (a'-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat a'))%Z /\
 c -[tm]->+ dst /\
 Stack3 n N (sixteen fourMore k) (sixteen nextEight i) (sixteen twoExtra t)
   (8+m) l R r h (4+u) (freshL rs' (N.to_nat a')) dst.
Proof.
 intros ka z d rs' E Q W W' J V A L D Y Act H.
 set (k':=twelve fourMore k). set (i':=twelve nextEight i).
 set (t':=twelve twoExtra t).
 assert (J0:2*thrice fourMore k'<=N) by (change (2*fourMore (thrice fourMore k')<=N) in J;unfold fourMore in J |- *;lia).
 destruct (rise_again n N k i t m l Rt r h u rs a c j w w' W W' J0 V A L D Y H)
   as (Al & Pass & Len & mid & Run & Rise).
 fold ka z d in Al,Pass,Len,Rise.
 assert (B:lin3e36_res.i0K ka+3<=2*thrice fourMore k').
 { unfold k',twelve,eight,fourth,thrice,twice,fourMore;lia. }
 assert (M:thrice nextEight i'+16=2*thrice fourMore k'+1).
 { unfold i',k',twelve,eight,fourth,thrice,twice,fourMore,nextEight;lia. }
 assert (WV:window ka (thrice nextEight i') (thrice twoExtra t') j).
 { clear - V A. unfold window,largeExp,margin,smallIndex,i',t',twelve,eight,fourth,thrice,twice,nextEight,twoExtra in *. lia. }
 destruct (resume_again n N k' i' t' (6+m) l Rt r h (3+u) z a w w' mid j post
    B M J WV ltac:(lia) ltac:(lia) (proj1 H) Al Pass Act Rise)
   as (R & a' & dst & Post & G & U & Step & Next).
 rewrite reset_fresh3 in Next.
 split;[unfold rs';rewrite rebuilt3_len;exact Len|].
 exists R,a',dst. exact (conj Post (conj G (conj U
    (conj (progress_trans _ _ _ _ Run Step) Next)))).
Qed.
End lin3e251_loop.

Module lin3e252_cycle.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e16_child lin3e19_cert lin3e27_merge lin3e27_law lin3e39_link lin3e227_upper
 lin3e236_fresh lin3e237_value lin3e237_cycle lin3e245_last lin3e236_deposit lin3e40_l3 lin3e38_up lin3e41_cyc lin3e230_cost lin3e243_range
 lin3e243_affine lin3e244_cap lin3e244_move lin3e244_loop lin3e251_loaded lin3e251_loop lin3e38_lvl lin3e39_inst.
Local Open Scope Z_scope.
Definition give4 ka :=
 let P:=front3 ka in
 EXG lam3 (kap3K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true) (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Definition cost4 ka :=
 let P:=front3 ka in
 phiG lam3 (kap3K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P).
Local Opaque lin3e35_kap.PK KR lin3e8_arith.gOut lin3e8_arith.trR psi OGc PEc cOv FF CD Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add
 N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e227_upper.tollL lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
Theorem cycle4_values ka r h u rs y :
 let st:=fill3 ka r u rs y in let P:=front3 ka in
 let d:=shift3 ka (3+u) r in let x:=frontLast ka d st in
 let g:=trainGap st in let gf:=backGap st in let t:=last rs 0 in
 (3<=ka)%nat -> rs<>[] -> series3 ka r h -> (5+length rs+u<=h)%nat ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 last (rebuilt3 ka d st) 0=T4G lam3 (kap3K ka) t /\
 forall X b,
 15*(X-6)=yield3 P x g ->
 15*b=price3 P x g-15*phi3 P 0+15*final3 P ->
 15*(X-6)=give4 ka t /\
 15*(thirdGap P gf-b)=15*Z.of_nat (y-2)+cost4 ka t.
Proof.
 intros st P d x g gf t K R F Len U.
 set (a:=shift3 ka u r) in *.
 set (b:=shift3 ka (S u) r). set (c:=shift3 ka (S (S u)) r).
 set (s1:=start3 ka r u rs y).
 set (s2:=advance3 ka b s1).
 pose proof (start3_length ka r u rs y) as L1. fold s1 in L1.
 destruct (two_shapes ka r (S u) s1 I) as (J & J' & L2 & _ & L3).
 fold b c s2 st in L2,L3,J'.
 change (length (rsOf st)=S (length (rsOf s1))) in L3.
 destruct (next_zone ka r h u (freshL rs y) K F ltac:(lia) ltac:(change (length rs+u<=h)%nat;lia) U I) as (V & _).
 change (aligned3 ka b s1) in V.
 destruct (next_zone ka r h (S u) s1 K F ltac:(lia) ltac:(lia) V J) as (W & _).
 change (aligned3 ka c s2) in W.
 destruct (next_zone ka r h (S (S u)) s2 K F ltac:(lia) ltac:(lia) W J') as (T & _).
 change (aligned3 ka d st) in T.
 pose proof (series_cap ka r h u rs F ltac:(lia)) as A.
 pose proof (series_cap ka r h (S u) (rsOf s1) F ltac:(lia)) as B.
 pose proof (series_cap ka r h (S (S u)) (rsOf s2) F ltac:(lia)) as C.
 pose proof (series_cap ka r h (3+u) (rsOf st) F ltac:(lia)) as D.
 pose proof (lvg3_K ka K) as L. change (PL ka 2) with P in L.
 pose proof (cycG_vals _ _ _ _ _ _ _ _ _ _ _ L rs (N.of_nat (y-2)) a b c d
    (proj1 U) R (proj2 U) A (proj2 V) B (proj2 W) C (proj2 T) D) as Z0.
 destruct Z0 as (_ & _ & _ & _ & _ & Z1 & _).
 split;[exact Z1|]. intros X m E Y.
 pose proof (cycG_newborn _ _ _ _ _ _ _ _ _ _ _ L rs (N.of_nat (y-2)) a b c d
    (proj1 U) R (proj2 U) A (proj2 V) B (proj2 W) C (proj2 T) D X m E Y) as Z2.
 rewrite nat_N_Z in Z2. exact Z2.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e227_upper.tollL lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K
 lin3e83_law.pK lin3e223_place.upperP.
End lin3e252_cycle.

Module lin3e252_link.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e16_child lin3e19_cert lin3e27_geo lin3e27_merge lin3e27_law lin3e39_link
 lin3e227_upper lin3e237_value lin3e236_deposit lin3e39_inst lin3e252_cycle lin3e39_sz.
Local Open Scope Z_scope.
Definition synced4 ka :=
 let P:=front3 ka in
 Sh0G lam3 (kap3K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true) (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Definition signed4 ka u G := 15*G+cost4 ka u.
Definition next4 ka := T4G lam3 (kap3K ka).
Import lin3e41_fin.
Local Opaque kapLv.
Lemma kap4_eq ka : kapT ka 2=kapLv lam3 (kap3K ka) (front3 ka).
Proof. rewrite (kapT_S ka 1). reflexivity. Qed.
Lemma lam4_eq : lamT 2=lamNext lam3.
Proof. exact (lamT_S 1). Qed.
Local Opaque lin3e35_kap.PK KR lam3 kap3K OGc PEc psi CD FF cOv LpN U16' debc cQ kapN.
Lemma signed_step4 ka u G X r :
 synced4 ka u G -> 15*r=signed4 ka u G -> 15*(X-6)=give4 ka u ->
 signed4 ka (next4 ka u) (X-2)=15*((lamT 2)*r+(kapT ka 2)).
Proof.
 intros S0a R H. set (P:=front3 ka) in *.
 pose proof (link_eqG lam3 (kap3K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) (FF_LfG P)) as U.
 rewrite kap4_eq,lam4_eq,kapLv_unf. fold (front3 ka). fold P. unfold tollL, final3, phi3, odd3, pc3 in U.
 unfold synced4 in S0a. unfold signed4,cost4,next4 in *. unfold give4 in H. cbv zeta in *. fold P in S0a,R,H |- *.
 exact (eq_sym (U u G r X S0a R H)).
Qed.
End lin3e252_link.

Module lin3e252_value.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e16_child lin3e16_turn lin3e20_zone lin3e223_place lin3e237_value lin3e245_cross
 lin3e245_fire lin3e238_cross lin3e236_deposit.
Local Open Scope Z_scope.
Lemma measured_data4 ka x g rho m s inc :
 let P:=front3 ka in
 measured4 ka x g rho m s inc ->
 15*(Z.of_N (deposit s m inc)-6)=yield3 P x g /\
 15*Z.of_N (bOf (fourthSize ka) s)=price3 P x g-15*phi3 P 0+15*final3 P.
Proof.
 intros P ((S0a & O & J & T) & E).
 assert (H:even4 ka=S (pc3 P)) by (unfold even4,pc3,P;lia).
 assert (Q:odd3 P=fourthSize ka) by (unfold odd3,pc3,fourthSize,Pnx,P;lia).
 rewrite H,psiE_cells in E.
 fold P in O,J,T. fold (pc3 P) in J,T. change (15*psi (FO (fourthSize ka) tE) s=price3 P x g) in J.
 split.
 - rewrite psiO_cells in J. unfold yield3,deposit,bigToken.
   unfold height3 in E. fold P in E. lia.
 - unfold phi3,final3. rewrite Q,(bOf_psi _ _ S0a). lia.
Qed.
End lin3e252_value.

Module lin3e252_amount.
Import lin3e9_unit lin3e39_link lin3e236_fresh lin3e237_cycle lin3e245_fire lin3e245_last lin3e236_deposit lin3e230_cost lin3e252_value lin3e243_range
 lin3e243_affine lin3e244_cap lin3e251_loaded lin3e39_inst lin3e252_cycle lin3e252_link.
Local Open Scope Z_scope.
Definition budget4 ka u := (give4 ka u+60+cost4 ka (next4 ka u))/15.
Definition balance4 ka u G := signed4 ka u G/15.
Lemma previous4 ka u a :
 (2<=a)%N -> 15*(Z.of_N a-6)=give4 ka u ->
 balance4 ka (next4 ka u) (Z.of_nat (N.to_nat a-2))=budget4 ka u.
Proof.
 intros L E. unfold balance4,budget4,signed4. rewrite <-E. f_equal. lia.
Qed.
Definition amounts4 ka u G r X :=
 15*r=signed4 ka u G /\ r=balance4 ka u G /\
 15*(X-6)=give4 ka u /\
 synced4 ka (next4 ka u) (X-2) /\
 (synced4 ka u G -> balance4 ka (next4 ka u) (X-2)=lamT 2*r+kapT ka 2).
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN
 lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Lemma measure_cycle4 ka r h i rs y g gf rho m s inc :
 let st:=fill3 ka r i rs y in let P:=front3 ka in
 let x:=frontLast ka (shift3 ka (3+i) r) st in
 let G:=Z.to_N (thirdGap P gf) in
 (3<=ka)%nat -> rs<>[] -> series3 ka r h -> (5+length rs+i<=h)%nat ->
 aligned3 ka (shift3 ka i r) (freshL rs y) ->
 trainGap st=g -> backGap st=gf -> Z.of_nat y<=2*thirdGap P gf ->
 measured4 ka x g rho m s inc ->
 amounts4 ka (last rs 0) (Z.of_nat (y-2)) (Z.of_N G-Z.of_N (bOf (fourthSize ka) s))
    (Z.of_N (deposit s m inc)).
Proof.
 intros st P x G K R J Len H A B Y M.
 pose proof (proj2 (cycle4_values _ _ _ _ _ _ K R J Len H)) as U. fold st in U.
 rewrite A,B in U. destruct (measured_data4 _ _ _ _ _ _ _ M) as (T & D).
 destruct (U _ _ T D) as (E & F).
 assert (W:Z.of_N G=thirdGap P gf) by (unfold G;lia).
 set (u:=last rs 0) in *.
 assert (Z0:15*(Z.of_N G-Z.of_N (bOf (fourthSize ka) s))=signed4 ka u (Z.of_nat (y-2))).
 { rewrite W. exact F. }
 split;[exact Z0|]. split.
 - unfold balance4. rewrite <-Z0,Z.mul_comm,Z.div_mul by lia. reflexivity.
 - split;[exact E|]. split.
   + exact (sh0G_next _ _ _ _ _ _ _ _ _ _ _ _ E).
   + intro Sync. unfold balance4. rewrite (signed_step4 _ _ _ _ _ Sync Z0 E).
     rewrite Z.mul_comm,Z.div_mul by lia. reflexivity.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN
 lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
End lin3e252_amount.

Module lin3e252_poly.
Import lin3e27_geo lin3e39_link lin3e227_upper lin3e237_value lin3e236_deposit lin3e39_inst lin3e252_cycle lin3e39_sz lin3e252_link lin3e238_poly.
Local Open Scope Z_scope.
Definition weight4 := 677418274301699724805134696232453601752095475284414832373794123475003440430074559043308154887991679511347513981668663896432036108304385.
Definition linear4 u k :=
 944414271586759509218923876605775079193577160655635731130126157652828982082077273606150046648153855391124481044897059590034141890882819184783524603926460048502990560627735698341885*u+
 2709673097206798899220538784929814407008381903081278913247881440099645351455548920460900617946216529072116159396926046449121614165442573*k.
Definition slope4 a :=
 247572534810839484784685580708944302360121090492586428707196700834474281442282796901405333755719501323005559975220734155879160032260572012810369865572232285894049273164307271302348800000*a^3-
 5549410503079524145603663431536259905553166121588327584229502270056691696669790583419348245549707062053892876260818883291797490518676490240*a^2-
 248783306720346233113552843486112087588821502366867096908599739903928819648207131078584960128*a+5576550308214145317735403743680887629090390004.
Lemma lam3_num : lam3=348534394263384082358462733980055476818149376.
Proof. vm_compute. reflexivity. Qed.
Lemma delta4 ka u :
 next4 ka u-u=weight4*vL lam3 (kap3K ka) u.
Proof.
 unfold next4,T4G,rcG,scG,reG,vL,muL,weight4.
 generalize (kap3K ka). intro k. rewrite lam3_num. ring.
Qed.
Lemma slope4_all k K UK a O E p c D o e b u v :
 let f:=phiG lam3 k K UK (128*a) O E p c D (1024*(a*a)) o e b in
 f v-f u=15*slope4 a*(v-u).
Proof.
 intros f. unfold f,phiG,gfG,EBG,Psi15G,g3G,rdG,rcG,rbG,scG,reG,muL,slope4. rewrite lam3_num. ring.
Qed.
Lemma cost4_delta ka u v :
 cost4 ka v-cost4 ka u=15*slope4 (4^Z.of_nat (front3 ka))*(v-u).
Proof. unfold cost4. cbv zeta. rewrite third_ff. apply slope4_all. Qed.
Lemma cost4_sum ka u :
 give4 ka u+cost4 ka u=15*(linear4 u (kap3K ka)+CONL (front3 ka)).
Proof.
 unfold give4,cost4. cbv zeta. set (P:=front3 ka). unfold pc3.
 rewrite (EXphiG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (FF_LfG P) u).
 unfold SFG. unfold CONL,tollL,phi3,final3,odd3,pc3.
 f_equal. f_equal.
 generalize (kap3K ka). intro k. unfold linear4,rdG,rcG,rbG,scG,reG,muL. rewrite lam3_num. ring.
Qed.
End lin3e252_poly.

Module lin3e252_formula.
Import lin3e27_geo lin3e38_k2 lin3e223_place lin3e236_deposit lin3e39_inst lin3e252_cycle lin3e39_sz lin3e252_link lin3e252_amount lin3e252_poly
 lin3e238_formula lin3e42_fast lin3e38_sz lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Lemma cost_const4 ka :
 (3<=ka)%nat -> let P:=front3 ka in
 4+CONL P=18*Z.of_nat P+17-64*4^Z.of_nat P.
Proof.
 intros K P. destruct (regA_PL ka 2 K) as (R & S0a & T).
 pose proof (CON_R P R S0a T) as C.
 assert (D:4^Z.of_nat (S (2*P+4))=4*4^Z.of_nat (S (2*P+3))).
 { replace (2*P+4)%nat with (S (2*P+3)) by lia. rewrite <- !p4_eq. apply fourS. }
 rewrite D in C. rewrite <- (p4_eq (S P)), fourS, p4_eq in C. lia.
Qed.
Definition amount4 a p u k :=
 18*p+17-64*a+linear4 u k+slope4 a*(weight4*vL lam3 k u).
Lemma budget4_eq ka u : (3<=ka)%nat ->
 let P:=front3 ka in
 budget4 ka u=amount4 (4^Z.of_nat P) (Z.of_nat P) u (kap3K ka).
Proof.
 intros K P. pose proof (cost4_delta ka u (next4 ka u)) as D.
 rewrite delta4 in D. fold P in D.
 pose proof (cost4_sum ka u) as E. fold P in E.
 pose proof (cost_const4 ka K) as F. cbv zeta in F. fold P in F.
 unfold budget4. set (x:=amount4 _ _ _ _).
 assert (H:give4 ka u+60+cost4 ka (next4 ka u)=x*15).
 { unfold x,amount4. rewrite <- Z.mul_assoc in D. lia. }
 rewrite H,Z.div_mul by lia. reflexivity.
Qed.
Lemma kap3_positive ka : (3<=ka)%nat -> 1<=kap3K ka.
Proof.
 intro K. rewrite kap3K_eq.
 pose proof (kapLv_form lam2 (kap2K ka) (upperP ka) 0) as E.
 pose proof (kap_positive ka K).
 pose proof (cost_const ka K) as D. cbv zeta in D.
 pose proof (regA_PL ka 1 K) as (R & _). change (RegSz (upperP ka)) in R.
 pose proof (A_big _ R). pose proof (n_A _ R).
 fold (upperP ka). unfold lamNext,muL,lam2 in E. unfold lam2. lia.
Qed.
End lin3e252_formula.

Module lin3e252_bounds.
Import lin3e27_geo lin3e39_inst lin3e252_poly lin3e252_formula.
Local Open Scope Z_scope.
Lemma slope4_bounds a : 1000000<=a ->
 1000000*a^3<=slope4 a*weight4<=2^1064*a^3.
Proof.
 intro A. assert (L:a<=a^2) by nia. assert (Q:a^2<=a^3) by nia.
 unfold slope4,weight4. lia.
Qed.
Lemma amount4_bounds a p u k :
 1000000<=a -> 0<=p -> 3*p<=a ->
 0<=u -> 1<=k -> 2^1100*vL lam3 k u<=a ->
 let r:=amount4 a p u k in
 9*(4*p+8)+111<=r /\ 12*(4*p+8)+16+4*r<=65536*a^4.
Proof.
 intros A P Q U K B r. set (v:=vL lam3 k u) in *.
 assert (V:1<=v) by (unfold v,vL;rewrite lam3_num;lia).
 assert (J:0<=linear4 u k<=a) by (unfold v,vL in B;rewrite lam3_num in B;unfold linear4;lia).
 pose proof (slope4_bounds _ A) as S0a.
 assert (L:a<=a^3) by nia. assert (F:a<=a^4) by (clear - A L S0a;nia).
 pose proof (Z.mul_le_mono_nonneg_r _ _ v ltac:(lia) (proj2 S0a)) as T.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (a^3) ltac:(clear - A;lia) B) as Y.
 replace (a^3*(2^1100*v)) with (2^1100*(a^3*v)) in Y by ring.
 replace (a^3*a) with (a^4) in Y by ring.
 rewrite <- (Z.mul_assoc (2^1064)) in T.
 assert (W:slope4 a*weight4<=slope4 a*weight4*v) by (clear - A S0a V v; nia).
 unfold r,amount4. fold v. rewrite Z.mul_assoc with (n:=slope4 a). split;lia.
Qed.
End lin3e252_bounds.

Module lin3e252_range.
Import lin3e20_zone lin3e27_geo lin3e236_deposit lin3e39_inst lin3e39_sz lin3e38_lvl lin3e252_link lin3e252_amount lin3e252_poly lin3e42_fast
 lin3e38_sz lin3e252_formula lin3e40_w4 lin3e15_ucls lin3e39_ncfz lin3e252_bounds.
Local Open Scope Z_scope.
Definition tiny4 ka u :=
 0<=u /\ 1<=kap3K ka /\ 2^1100*vL lam3 (kap3K ka) u<=4^Z.of_nat (front3 ka).
Definition lift4 a :=
 2709673097206798899220538784929814407008381903081278913247881440099645351455548920460900617946216529072116159396926046449121614165442573+slope4 a*weight4.
Lemma linear_shift4 a p u k :
 amount4 a p u k=(18*p+17-64*a)+10*u+lift4 a*vL lam3 k u.
Proof.
 unfold amount4,lift4,linear4,vL. rewrite lam3_num. generalize (slope4 a). intro s. ring.
Qed.
Lemma fourth_shift ka u : (3<=ka)%nat ->
 let P:=front3 ka in let a:=4^Z.of_nat P in
 budget4 ka u=4+CONL P+10*u+lift4 a*vL lam3 (kap3K ka) u.
Proof.
 intros K P a. unfold a,P. rewrite (budget4_eq ka u K), linear_shift4, (cost_const4 ka K).
 reflexivity.
Qed.
Lemma fourth_factor ka u : (3<=ka)%nat ->
 let a:=4^Z.of_nat (front3 ka) in
 vL (lamT 2) (kapT ka 2) (budget4 ka u)=
 weight4*(10+(lam3-1)*lift4 a)*vL lam3 (kap3K ka) u.
Proof.
 intros K a. set (P:=front3 ka) in *.
 unfold vL at 1. rewrite Z.add_comm,kap4_eq,lam4_eq,kapLv_form.
 rewrite (fourth_shift ka u K). fold (front3 ka) P a.
 generalize (CONL P),(kap3K ka),(lift4 a). intros C k L.
 unfold vL,weight4,muL. rewrite lam3_num. ring.
Qed.
Lemma fourth_range ka u : (3<=ka)%nat -> tiny4 ka u ->
 lo4K ka<=budget4 ka u<=M4K ka /\ 0<=vL (lamT 2) (kapT ka 2) (budget4 ka u).
Proof.
 intros K (U & J & V). set (P:=front3 ka) in *.
 pose proof (proj1 (regA_PL ka 2 K)) as R. change (RegSz (front3 ka)) in R. fold P in R.
 pose proof (A_big _ R) as A. pose proof (n_A _ R) as D.
 pose proof (amount4_bounds _ (Z.of_nat P) _ _ A ltac:(clear - P;lia) ltac:(clear - D P;lia) U J V) as E.
 split.
 - rewrite (budget4_eq _ _ K). fold P.
   assert (Y:4^Z.of_nat (Pnx P)=65536*(4^Z.of_nat P)^4).
   { unfold Pnx. replace (Z.of_nat (4*P+8)) with (8+Z.of_nat P*4) by (clear - P;lia).
     rewrite Z.pow_add_r,Z.pow_mul_r by (clear - A P;lia). reflexivity. }
   unfold lo4K,M4K,RloG. change (PL ka 3) with (Pnx P).
   change (ub ucb3) with 3%N. rewrite Y.
   unfold Pnx. cbv zeta in E. split;[(clear - E P;lia)|apply Z.div_le_lower_bound;(clear - E P;lia)].
 - rewrite (fourth_factor ka u K). fold P.
   pose proof (slope4_bounds _ A) as S0a. unfold lift4.
   assert (G:0<=slope4 (4^Z.of_nat P)*weight4) by (eapply Z.le_trans;[|exact (proj1 S0a)];apply Z.mul_nonneg_nonneg;[(clear;lia)|apply Z.pow_nonneg;(clear - A P;lia)]).
   apply Z.mul_nonneg_nonneg;unfold weight4,vL in *;rewrite lam3_num in *;(clear - A G J P U;lia).
Qed.
End lin3e252_range.

Module lin3e264_step.
Import lin3e263_age lin3e263_rule lin3e259_block lin3e263_live lin3e264_layout.
Local Open Scope nat_scope.
Definition compactInv n N l Rt d f profile A b Q top :=
 LiveInv n N l Rt (layout d f profile b Q) A 1 b Q top.
Definition advanceTop ka d f profile A b Q top :=
 topAfter (layout d f profile b Q) (profile (extraCount b Q)) (established A 1 b) Q
    (currentR ka A Q) top.
Local Opaque extra topAfter currentR LiveInv.
End lin3e264_step.

Module lin3e276_stop.
Import lin3e41_tow lin3e230_enter lin3e229_hit lin3e237_value lin3e257_gate lin3e257_budget lin3e273_local lin3e276_trail lin3e232_odd lin3e233_middle
 lin3e246_phase lin3e230_cost lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3r13_psi lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone
 lin3e34_tr lin3e38_up lin3e276_enter lin3e232_high lin3e38_lvk lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Definition short_input P x g gf :=
 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) /\
 2*thirdGap P gf<p4 (S (Pnx P)).
Lemma measured_short P x g gf s m :
 (5<=P)%nat -> short_input P x g gf ->
 0<=hitValue P x (Z.of_N g) -> 0<=thirdGap P gf ->
 measured_child P x g s m ->
 let q:=S (Pnx P) in let G:=Z.to_N (thirdGap P gf) in
 middle q (atOdd q s G) /\ Z.of_N G<psi (FO q tE) s.
Proof.
 intros J (D & W) C U (_ & E & _) q G.
 unfold price3,pc3 in E.
 pose proof (high_region P _ J D) as T.
 pose proof (high_ceiling P _ C) as V.
 rewrite <- E in T,V. fold q in T,V,W,E.
 assert (Q:(5<=q)%nat) by (unfold q,Pnx;lia).
 pose proof (lin3e38_lvk.p4_lin q Q) as X. rewrite <-p4_eq in X.
 unfold middle,atOdd,G. rewrite Z2N.id by lia. rewrite fourS.
 clear - T V W Q X U. lia.
Qed.
Definition stops_above P r row x g gf :=
 forall s n Y, (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m, left_labels P (rsOf row) r s n Bs /\ ge2 Bs /\
 measured_child P x g u m /\
 forall l Rt, exists dst,
 upAt P l s n Y (denZ P [lvOf P row] Rt) -[tm]->+ dst /\
 stoppedOdd (S (Pnx P)) (den Rt 0inf) dst
    (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)).
Theorem short_carry d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 (5<=P)%nat -> LvD d -> InvLd d row -> Firstd d r rs ->
 payable d r (brief row) -> short_input P x g gf ->
 stops_above P r row x g gf.
Proof.
 intros row P x J D H F B A s n Y S0 R.
 destruct (paid_child d r rs G g gf s n Y D H F B S0 R)
   as (Bs & u & m & E & T & U & Run).
 destruct (proj2 B) as ((C & _) & V & _).
 destruct (measured_short P x g gf u m J A C V U) as (M & L).
 destruct (stop_odd (Pnx P) u m _ (proj1 U) L) as (O & Next).
 exists Bs,u,m. refine (conj E (conj T (conj U _))).
 intros l Rt. eexists. split.
 - exact (progress_evstep_trans _ _ _ _ (Run l Rt)
     (Next (ls l (btoks Bs)) (den Rt 0inf))).
 - exact (conj O (conj M eq_refl)).
Qed.
End lin3e276_stop.

Module lin3e277_balance.
Import lin3e41_tow lin3e237_value lin3e257_div lin3e257_gate lin3e230_cost lin3b1_jump lin3e9_unit lin3e16_turn lin3e20_zone lin3e276_enter
 lin3e258_forecast.
Local Open Scope Z_scope.
Lemma measured_bill P x g s m :
 measured_child P x g s m ->
 Z.of_N (bOf (S (Pnx P)) s)=bill P x g/15.
Proof.
 intros (H & E & _).
 rewrite (bOf_psi _ _ H).
 pose proof (proj2 (exact_fees P x g)) as T.
 unfold bill,phi3,final3 in T |- *.
 assert (Q:odd3 P=S (Pnx P)) by (unfold Pnx,odd3,pc3;lia).
 rewrite Q in T |- *. lia.
Qed.
Local Opaque outR bill thirdGap KR.
Lemma child_arrival d r j G g gf u m :
 let P:=dP d in let q:=S (Pnx P) in
 0<=thirdGap P gf ->
 measured_child P (outR d r j) g u m ->
 (u<=2*LpN q)%N /\
 Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (bOf q u)=
    forecast d r (j,G,Some g,Some gf).
Proof.
 intros P q L H. split;[exact (proj1 H)|].
 unfold q. rewrite Z2N.id by exact L. rewrite (measured_bill _ _ _ _ _ H).
 reflexivity.
Qed.
End lin3e277_balance.

Module lin3e277_rows.
Import lin3e41_tow lin3e230_enter lin3e257_gate lin3e257_budget lin3e273_local lin3e276_trail lin3e246_phase lin3e230_cost lin3r_rules lin3r_round
 lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e34_tr lin3e276_enter lin3e276_stop lin3e258_forecast lin3e263_scheme
 lin3e263_age lin3e263_rule.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition last_test d r (v:fields) :=
 let '(j,_,a,b):=v in
 match a,b with
 | Some g, Some gf=>5<=dP d /\ short_input (dP d) (outR d r j) g gf
 | _,_=>False
 end.
Fixpoint stop_checks ds mode Q r top {struct ds} : Prop :=
 match ds with
 | []=>False
 | d::tail=>
    let v:=valueAt d tail mode Q r top in
    fullAt Q=true /\ payable d r v /\
    match tail with
    | []=>last_test d r v
    | _::_=>stop_checks tail (older mode) (upperTime mode Q) (forecast d r v) top
    end
 end.
Fixpoint stopped_rows ds ss r s n l Rt dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ stoppedOdd (S (Pnx P)) (den Rt 0inf) dst
                        (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf))
    | _::_=>stopped_rows tail t (forecast d r v) u m (ls l (btoks Bs)) Rt dst
    end
 | _,_=>False
 end.
Definition run_rows d ds row t r :=
 let P:=dP d in
 forall s n Y, (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=r)%Z ->
 forall l Rt, exists dst,
 upAt P l s n Y (denZ P (zoneT (d::ds) (row::t) []) Rt) -[tm]->+ dst /\
 stopped_rows (d::ds) (row::t) r s n l Rt dst.
Local Opaque payable forecast outR KR thirdGap measured_child stoppedOdd.
Lemma last_stop d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in
 LvD d -> InvLd d row -> Firstd d r rs -> payable d r (brief row) ->
 last_test d r (brief row) -> run_rows d [] row [] r.
Proof.
 intros row D H F B [J A]. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 destruct (short_carry d r rs G g gf J D H F B A s n Y S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (Run l Rt) as (dst & U & V).
 exists dst. split;[exact U|].
 exists Bs,u,m. exact (conj E (conj T (conj M (conj eq_refl V)))).
Qed.
End lin3e277_rows.

Module lin3e277_relay.
Import lin3e41_tow lin3e230_enter lin3r_rules lin3e9_unit lin3e20_zone lin3e277_rows lin3e230_loop lin3e221_loop lin3e223_eight lin3e222_child
 lin3e223_place lin3e224_rear lin3e227_relay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tower_stop ka N k i t l Rt ds ss dst :=
 exists u x, carryData ka (nextEight i) (twoExtra t) u x /\
 stopped_rows ds ss (balanceAt ka i t) u x (relayLeft ka N k i t l) Rt dst.
Local Opaque stopped_rows lin3e9_inv.btoks lin3e230_cost.thirdGap.
Theorem relay_stop n N k i t l Rt d ds row rows c :
 let ka:=level n in
 dP d=upperP ka ->
 run_rows d ds row rows (balanceAt ka i t) ->
 Relay n N k i t l (denZ (upperP ka) (zoneT (d::ds) (row::rows) []) Rt) c ->
 exists dst, c -[tm]->+ dst /\ tower_stop ka N k i t l Rt (d::ds) (row::rows) dst.
Proof.
 intros ka Size Run (_ & _ & _ & G & A & s & m & u & x & B & C & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (proj1 C) as T. rewrite upperSize in D,T.
 set (gap:=newGap ka (nextEight i) (twoExtra t) s m).
 set (R:=N.of_nat (afterChild ka gap)).
 assert (E:(Z.of_N R-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z).
 { unfold R,gap. fold ka in D. lia. }
 unfold run_rows in Run. rewrite Size in Run.
 destruct (Run u x R T E (relayLeft ka N k i t l) Rt) as (dst & Path & Z0).
 unfold upAt in Path. unfold R in Path. rewrite Nat2N.id in Path.
 unfold ascent. rewrite upperSize. rewrite lin3d31_orbit.phiO_N in Path.
 exists dst. split;[exact Path|]. exists u,x. exact (conj C Z0).
Qed.
End lin3e277_relay.

Module lin3e277_lift.
Import lin3e41_tow lin3e257_budget lin3e273_local lin3r_round lin3e9_inv lin3e20_zone lin3e34_tr lin3e276_enter lin3e258_forecast lin3e277_balance
 lin3e277_rows.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque forecast lin3e257_gate.outR lin3e9_unit.KR lin3e230_cost.thirdGap measured_child lin3e246_phase.stoppedOdd.
Lemma lift_stop d e ds r rs G g gf z t :
 let row:lst:=(rs,G,Some g,Some gf) in let v:=brief row in
 LvD d -> ChD d e -> InvLd d row -> Firstd d r rs ->
 payable d r v -> run_rows e ds z t (forecast d r v) ->
 run_rows d (e::ds) row (z::t) r.
Proof.
 intros row v D C H F B N. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 set (P:=dP d) in *.
 destruct (paid_child d r rs G g gf s n Y D H F B S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (child_arrival d r (length rs) G g gf u m (proj1 (proj2 (proj2 B))) M)
   as [A J].
 assert (Size:dP e=Pnx P) by exact (proj1 C). fold P in A,J. rewrite <-Size in A,J.
 set (zs:=zoneT (e::ds) (z::t) []).
 specialize (Run l (runsZ (Pnx P) zs Rt)).
 destruct (N u m _ A J (ls l (btoks Bs)) Rt) as (dst & U & V).
 fold zs in U. rewrite Size in U.
 exists dst. split;[exact (progress_trans _ _ _ _ Run U)|].
 exists Bs,u,m. exact (conj E (conj T (conj M V))).
Qed.
End lin3e277_lift.

Module lin3e277_timed.
Import lin3e41_tow lin3e273_local lin3e38_up lin3e258_forecast lin3e257_counts lin3e257_free lin3e263_scheme lin3e263_age lin3e263_tick lin3e259_shape
 lin3e259_linked lin3e258_scale lin3e277_rows lin3e277_lift.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque forecast lin3e257_gate.outR lin3e9_unit.KR payable lin3e230_cost.thirdGap lin3e259_origin.recover run_rows last_test.
Theorem timed_stop d ds mode Q r top s t :
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 timed (d::ds) (s::t) mode Q top ->
 stop_checks (d::ds) mode Q r top ->
 run_rows d ds s t r.
Proof.
 revert d mode Q r s t. induction ds as [|f ds IH];intros d mode Q r s t D K T F X B.
 - destruct X as (A & -> & <-).
   cbn [stop_checks valueAt] in B. destruct B as (C & L & V).
   destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   exact (last_stop d r rs G g gf (proj1 D) (proj1 T) F L V).
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   pose proof (proj1 (linked_summary d f s u r (proj1 D) K (proj1 Init) F)) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   rewrite P,M in E.
   cbn [stop_checks valueAt] in B. rewrite E in B.
   destruct B as (C & L & V).
   destruct (full_form _ _ _ A C) as (rs & G & g & gf & ->).
   pose proof (paid_forecast d f rs G g gf z u r (proj1 D) J (proj1 T) F Init L) as W.
   rewrite <-W in Init.
   exact (lift_stop d f ds r rs G g gf z t (proj1 D) J (proj1 T) F L
    (IH f (older mode) (upperTime mode Q) _ z t (proj2 (proj2 D))
       (proj2 (proj2 (proj2 J))) (proj2 (proj2 T)) (initial_first _ _ _ _ _ J Init) Y V)).
Qed.
End lin3e277_timed.

Module lin3e277_live.
Import lin3e41_tow lin3r_rules lin3e38_up lin3e263_scheme lin3e263_age lin3e258_scale lin3e277_rows lin3e277_timed lin3e221_loop lin3e255_tick
 lin3e259_block lin3e263_live lin3e38_k2 lin3e277_relay lin3e264_step lin3e264_layout lin3e268_profile lin3e270_complete lin3e257_measured
 lin3e137_cnt lin3e41_fin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition live_stopped n N l Rt ds A h skip Q top dst :=
 let mode:=established A h skip in
 let ss:=buildAt ds mode Q (currentR (level n) A Q) top in
 tower_stop (level n) N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt ds ss dst.
Local Opaque buildAt stop_checks timed TInv lin3e227_relay.balanceAt tower_stop.
Theorem live_stop n N l Rt a b w tail A h skip Q top c :
 let ka:=level n in let ds:=root ka a b w::tail in let mode:=established A h skip in
 TowD ds -> stop_checks ds mode Q (currentR ka A Q) top ->
 LiveInv n N l Rt ds A h skip Q top c ->
 exists dst, c -[tm]->+ dst /\ live_stopped n N l Rt ds A h skip Q top dst.
Proof.
 intros ka ds mode D B H.
 assert (K:fixedClass (root ka a b w)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 unfold LiveInv in H. unfold live_stopped. fold ka mode in H |- *.
 set (ss:=buildAt ds mode Q (currentR ka A Q) top) in *.
 destruct H as (X & T & Al & R).
 destruct ss as [|s t];[contradiction|].
 assert (F:Firstd (root ka a b w) (currentR ka A Q) (rsOf s)) by exact (proj2 Al).
 pose proof (timed_stop (root ka a b w) tail mode Q _ _ s t D K T F X B) as Run.
 exact (relay_stop n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q)
    l Rt (root ka a b w) tail s t c eq_refl Run R).
Qed.
Definition stop_turn ka d f p A b Q top :=
 stop_checks (layout d f p b Q) (established A 1 b) Q (currentR ka A Q) top.
Definition stopped_turn n N l Rt d f p A b Q top :=
 live_stopped n N l Rt (layout d f p b Q) A 1 b Q top.
Theorem level_stop n irr l Rt v x u y a j w A b Q top c :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 2*pairsAt A Q<=N -> stop_turn ka d f p A b Q top ->
 compactInv n N l Rt d f p A b Q top c ->
 exists dst, c -[tm]->+ dst /\ stopped_turn n N l Rt d f p A b Q top dst.
Proof.
 intros ka N d f p H B T.
 pose proof (level_profile (S n) irr Q A b a j w v x u y H) as D.
 cbv zeta in D. replace (S n+3) with ka in D by (unfold ka,level;lia).
 exact (live_stop n N l Rt (ka+5) (ka+6) v
    (f::map p (seq 0 (extraCount b Q))) A 1 b Q top c D B T).
Qed.
End lin3e277_live.

Module lin3e284_period.
Import lin3e263_age lin3e263_rule lin3e259_block lin3e263_period lin3e264_height lin3e264_layout lin3e255_depth lin3e277_rows lin3e277_live.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma stop_full d ds e mode Q r top :
 stop_checks (d::ds) mode Q r top -> extra (d::ds) e mode Q=[e].
Proof.
 revert d mode Q r. induction ds as [|f t IH];intros d mode Q r [F [_ S0]];
 cbn [extra];rewrite F;[reflexivity|exact (IH f _ _ _ S0)].
Qed.
Definition cycle_length m := 4^(S (S m)).
Definition cycle_depth m := 3+2*(S (S m)).
Theorem stop_date ka d f p A b Q top :
 16*b<=Q -> stop_turn ka d f p A b Q top ->
 Q+1=16*b+cycle_length (extraCount b Q).
Proof.
 intros L T. pose proof (stop_full d (f::map p (seq 0 (extraCount b Q))) d
     (established A 1 b) Q (currentR ka A Q) top T) as E.
 apply (proj1 (growth_period _ _ _ _ _ _ _ L)) in E.
 change (Nat.divide (4^length (layout d f p b Q)) (Q-16*b+1)) in E.
 rewrite layout_length,height_div in E.
 pose proof (proj1 (height_band (Q-16*b))) as U.
 unfold cycle_length,extraCount.
 replace (S (S (height (Q-16*b)-2))) with (height (Q-16*b)) by lia. lia.
Qed.
Lemma period_turns m : turns (cycle_depth m)=cycle_length m.
Proof.
 unfold turns,cycle_length,cycle_depth. rewrite four_pow.
 replace (3+2*S (S m)-3) with (2*S (S m)) by lia. reflexivity.
Qed.
End lin3e284_period.

Module lin3e307_dates.
Import lin3e263_age lin3e263_period lin3e281_clock lin3e283_age lin3e283_scheme lin3e284_shelf lin3e284_period.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition cycle_at b m k := 16*b+k*cycle_length m.
Lemma cycle_at_due b m k : cycle_at b m (S k)=due m b k+1.
Proof.
 unfold cycle_at,due,request_time,firstTime,cycle_length. rewrite Nat.mul_succ_l.
 pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia)). lia.
Qed.
Lemma shift_schedule ds ss Q top mode n j k :
 length ds=S n -> scheduled ds ss (Stamp mode n j) Q top ->
 scheduled ds ss (Stamp mode n k) Q top.
Proof.
 revert ds ss Q mode. induction n as [|n IH];intros [|d ds] [|s t] Q mode L H;
   try discriminate;try contradiction.
 - destruct ds;[exact H|discriminate].
 - destruct ds as [|e ds];[discriminate|].
   split;[exact (proj1 H)|].
   specialize (IH (e::ds) t (upperTime mode Q) (older mode) (Nat.succ_inj _ _ L)).
   rewrite age_lower. destruct H as [_ H]. rewrite age_lower in H. exact (IH H).
Qed.
End lin3e307_dates.

Module lin3e526_rows.
Import lin3e41_tow lin3e257_gate lin3e257_budget lin3e276_stop lin3e277_balance lin3e277_rows lin3e232_odd lin3r_round lin3b2_rle lin3e9_inv
 lin3e20_zone lin3e34_tr lin3e526_child lin3e258_forecast.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3e227_relay.balanceAt outR lin3e257_div.token
 lin3e257_div.bill lin3e9_unit.KR lin3e230_cost.thirdGap lin3e229_hit.hitValue lin3e237_value.price3.
Theorem scan_stop d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 (5<=P)%nat -> charged d r rs G g gf -> short_input P x g gf ->
 stops_above P r row x g gf.
Proof.
 intros row P x J B A s n Y S0 R.
 destruct (scan_child d r rs G g gf s n Y B S0 R)
   as (Bs & u & m & E & T & U & Run).
 destruct B as (_ & _ & (C & _) & V).
 destruct (measured_short P x g gf u m J A C V U) as (M & L).
 destruct (stop_odd (Pnx P) u m _ (proj1 U) L) as (O & Next).
 exists Bs,u,m. refine (conj E (conj T (conj U _))).
 intros l Rt. eexists. split.
 - exact (progress_evstep_trans _ _ _ _ (Run l Rt)
     (Next (ls l (btoks Bs)) (den Rt 0inf))).
 - exact (conj O (conj M eq_refl)).
Qed.
Lemma scan_last d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in
 charged d r rs G g gf ->
 last_test d r (brief row) -> run_rows d [] row [] r.
Proof.
 intros row B [J A]. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 destruct (scan_stop d r rs G g gf J B A s n Y S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (Run l Rt) as (dst & U & V).
 exists dst. split;[exact U|].
 exists Bs,u,m. exact (conj E (conj T (conj M (conj eq_refl V)))).
Qed.
Lemma scan_lift d e ds r rs G g gf z t :
 let row:lst:=(rs,G,Some g,Some gf) in let v:=brief row in
 dP e=Pnx (dP d) -> charged d r rs G g gf -> run_rows e ds z t (forecast d r v) ->
 run_rows d (e::ds) row (z::t) r.
Proof.
 intros row v Size B N. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 set (P:=dP d) in *.
 destruct (scan_child d r rs G g gf s n Y B S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 B))) M)
   as [A J].
 fold P in Size. fold P in A,J. rewrite <-Size in A,J.
 set (zs:=zoneT (e::ds) (z::t) []).
 specialize (Run l (runsZ (Pnx P) zs Rt)).
 destruct (N u m _ A J (ls l (btoks Bs)) Rt) as (dst & U & V).
 fold zs in U. rewrite Size in U.
 exists dst. split;[exact (progress_trans _ _ _ _ Run U)|].
 exists Bs,u,m. exact (conj E (conj T (conj M V))).
Qed.
End lin3e526_rows.

Module lin3e526_stop.
Import lin3e41_tow lin3e257_budget lin3e277_rows lin3e20_zone lin3e34_tr lin3e526_child lin3e258_forecast lin3e526_rows.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3e227_relay.balanceAt lin3e257_gate.outR
 lin3e257_div.token lin3e257_div.bill lin3e9_unit.KR lin3e230_cost.thirdGap lin3e229_hit.hitValue lin3e237_value.price3.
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
Theorem stops_sound d ds row t r : stops d ds row t r -> run_rows d ds row t r.
Proof.
 revert d row t r. induction ds as [|e es IH];
 intros d [[[rs G] [g|]] [gf|]] t r;try contradiction.
 - intros [B L]. destruct t;[exact (scan_last _ _ _ _ _ _ B L)|contradiction].
 - intros [B L]. destruct t as [|z zs];[contradiction|].
   destruct L as [E U]. exact (scan_lift _ _ _ _ _ _ _ _ _ _ E B (IH _ _ _ _ U)).
Qed.
End lin3e526_stop.

Module lin3e538_residue.
Import lin3e252_poly lin3e252_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc
 lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3
 lin3e252_amount.budget4 lin3e39_inst.lam3.
Lemma lift4_zero a : exists b, lift4 a=lift4 0+a*b.
Proof.
 exists ((247572534810839484784685580708944302360121090492586428707196700834474281442282796901405333755719501323005559975220734155879160032260572012810369865572232285894049273164307271302348800000*a^2-
 5549410503079524145603663431536259905553166121588327584229502270056691696669790583419348245549707062053892876260818883291797490518676490240*a-248783306720346233113552843486112087588821502366867096908599739903928819648207131078584960128)*weight4).
 unfold lift4,slope4. ring.
Qed.
Local Opaque lift4.
End lin3e538_residue.
